-- The after-the-fact audit of final mirror credit (tools/accept_audit.py runs these; Julian, 19 Dec 2026 13:36Z:
-- the red alert alone is not a go-live gate). READ ONLY: every block is one SELECT (a WITH ... SELECT); nothing here
-- writes, and tools/accept_audit.py refuses a statement that is not a SELECT and runs them on a read-only connection.
--
-- Tables read (the submissions D1; their schema: lib/submitstore.ts SCHEMA, lib/acceptshadow.ts ACCEPT_SCHEMA and
-- PR_LEDGER_SCHEMA): sub_accept, sub_accept_double, sub_queue, sub_receipts, main_sync, main_files, pr_ledger_c9_rows.
--
-- The accepted rows (acc): every sub_accept row finalized by the mirror (live: mirror_state = 'done')
-- and every shadow row that would have been (its first evaluation would_credit = 1: sub_accept_double), with the bytes
-- the receipt names (sub_receipts.git_blob) and when the credit was (or would have been) final (credit_at).
-- Pending accepts (waiting) are monitored separately, at any age, and never count as credits or landings.
-- The credit identities of a path (cred): each receipt of the path finalized by the mirror or landed with a credit
-- (owed, held, withheld, ok), each shadow row that would have credited, and a pull request the PR ledger records as
-- merged for the path. Each block returns rows (kind, path, seq, basis, at, detail).
--
-- @common
WITH cur AS (SELECT load_gen FROM main_sync WHERE k = 1),
waiting AS (
  SELECT a.seq, a.path, a.accepted_at, 'waiting' AS basis, q.state AS qstate, a.mirror_state
  FROM sub_accept a LEFT JOIN sub_queue q ON q.seq = a.seq
  WHERE (q.state = 'accepted' OR a.mirror_state = 'pending') AND COALESCE(a.mirror_state, '') != 'done'
    AND NOT (COALESCE(q.state, '') = 'accepted' AND COALESCE(q.credit, '') IN ('owed', 'held', 'withheld', 'ok') AND q.landed_at IS NOT NULL)),
acc AS (
  SELECT a.seq, a.path, r.git_blob AS blob, a.mirror_state, a.mirror_sha, a.outcome, q.state AS qstate,
    CASE WHEN a.mirror_state = 'done'
      OR (COALESCE(q.state, '') = 'accepted' AND COALESCE(q.credit, '') IN ('owed', 'held', 'withheld', 'ok') AND q.landed_at IS NOT NULL)
      THEN 'live' ELSE 'shadow' END AS basis,
    CASE WHEN a.mirror_state = 'done' THEN COALESCE(a.mirror_at, q.landed_at, a.accepted_at)
      WHEN COALESCE(q.state, '') = 'accepted' AND COALESCE(q.credit, '') IN ('owed', 'held', 'withheld', 'ok') AND q.landed_at IS NOT NULL
        THEN q.landed_at
      ELSE COALESCE(d.credit_at, a.accepted_at) END AS credit_at
  FROM sub_accept a JOIN sub_receipts r ON r.seq = a.seq LEFT JOIN sub_queue q ON q.seq = a.seq
    LEFT JOIN sub_accept_double d ON d.seq = a.seq
  WHERE a.mirror_state = 'done'
    OR (COALESCE(q.state, '') = 'accepted' AND COALESCE(q.credit, '') IN ('owed', 'held', 'withheld', 'ok') AND q.landed_at IS NOT NULL)
    OR (a.mirror_state IS NULL AND COALESCE(q.state, '') != 'accepted' AND d.seq IS NOT NULL)),
cred AS (
  SELECT r.path, 'receipt:' || r.seq AS ident FROM sub_receipts r JOIN sub_queue q ON q.seq = r.seq
    WHERE r.path IN (SELECT path FROM acc)
      AND ((q.state = 'accepted' AND (EXISTS (SELECT 1 FROM sub_accept a WHERE a.seq = q.seq AND a.mirror_state = 'done')
            OR (COALESCE(q.credit, '') IN ('owed', 'held', 'withheld', 'ok') AND q.landed_at IS NOT NULL)))
        OR (q.state = 'landed' AND q.credit IN ('owed', 'held', 'withheld', 'ok')))
  UNION ALL
  SELECT path, 'receipt:' || seq FROM acc WHERE basis = 'shadow'
  UNION ALL
  SELECT l.path, 'pr:' || COALESCE(l.pr, '?') FROM pr_ledger_c9_rows l WHERE l.merged = 1 AND l.path IN (SELECT path FROM acc))
-- @check multi_credit
-- a path with more than one credit identity
SELECT 'multi_credit' AS kind, c.path AS path, NULL AS seq, NULL AS basis, NULL AS at,
    COUNT(DISTINCT c.ident) || ' credits: ' || group_concat(DISTINCT c.ident) AS detail
  FROM cred c GROUP BY c.path HAVING COUNT(DISTINCT c.ident) > 1
-- @check accepted_no_landing
-- a final/shadow row with no matching landing, while main
-- does not hold the path with the accepted bytes either (tools/accept_audit.py: a row younger than --grace-hours is
-- pending, not a violation)
SELECT 'accepted_no_landing' AS kind, acc.path AS path, acc.seq AS seq, acc.basis AS basis, acc.credit_at AS at,
    'state ' || COALESCE(acc.qstate, '?') || ', mirror ' || COALESCE(acc.mirror_state, '-') || ', outcome '
      || COALESCE(acc.outcome, '-') || ', main ' || COALESCE(f.blob, 'absent') AS detail
  FROM acc LEFT JOIN main_files f ON f.path = acc.path AND f.load_gen = (SELECT load_gen FROM cur)
  WHERE NOT (CASE acc.basis WHEN 'live' THEN COALESCE(acc.mirror_state = 'done' AND acc.mirror_sha IS NOT NULL, 0)
               ELSE COALESCE(acc.outcome, '') = 'landed' OR COALESCE(acc.qstate, '') = 'landed' END)
    AND f.blob IS NOT acc.blob
UNION ALL
SELECT 'waiting_to_land', path, seq, basis, accepted_at,
    'checked, waiting to land: state ' || COALESCE(qstate, '?') || ', mirror ' || COALESCE(mirror_state, '-')
  FROM waiting
-- @check landing_other_bytes
-- a landing of an accepted row's path with other bytes: main holds them, a pull request merged them (or deleted the
-- path), or another receipt of the path landed or was credited with them
SELECT 'landing_other_bytes' AS kind, acc.path AS path, acc.seq AS seq, acc.basis AS basis, acc.credit_at AS at,
    'main has ' || f.blob || ', accepted ' || acc.blob AS detail
  FROM acc JOIN main_files f ON f.path = acc.path AND f.load_gen = (SELECT load_gen FROM cur) WHERE f.blob IS NOT acc.blob
UNION ALL
SELECT 'landing_other_bytes', acc.path, acc.seq, acc.basis, acc.credit_at,
    'pr #' || COALESCE(l.pr, '?') || ' merged ' || COALESCE(l.blob, '(the path deleted)') || ', accepted ' || acc.blob
  FROM acc JOIN pr_ledger_c9_rows l ON l.path = acc.path AND l.merged = 1 WHERE l.blob IS NOT acc.blob
UNION ALL
SELECT 'landing_other_bytes', acc.path, acc.seq, acc.basis, acc.credit_at,
    'receipt ' || o.seq || ' (' || q.state || ') has ' || o.git_blob || ', accepted ' || acc.blob
  FROM acc JOIN sub_receipts o ON o.path = acc.path AND o.seq != acc.seq
    JOIN sub_queue q ON q.seq = o.seq
      AND (q.state = 'landed' OR (q.state = 'accepted' AND (EXISTS (SELECT 1 FROM sub_accept a WHERE a.seq = q.seq AND a.mirror_state = 'done')
        OR (COALESCE(q.credit, '') IN ('owed', 'held', 'withheld', 'ok') AND q.landed_at IS NOT NULL))))
    WHERE o.git_blob IS NOT acc.blob
-- @check external_same_bytes
-- a landing of the same bytes by someone else: a merged pull request, or another receipt landed or credited.
-- Compare with final mirror credit for live rows, hypothetical acceptance credit for shadow rows.
SELECT 'external_same_bytes' AS kind, acc.path AS path, acc.seq AS seq, acc.basis AS basis, acc.credit_at AS at,
    'pr #' || COALESCE(l.pr, '?') || ' merged the same bytes (filed ' || COALESCE(l.filing_at, '?') || ', '
      || CASE WHEN l.filing_at IS NULL THEN 'unknown' WHEN l.filing_at >= acc.credit_at THEN 'after' ELSE 'before' END
      || ' the ' || CASE acc.basis WHEN 'live' THEN 'final credit' ELSE 'hypothetical credit' END || ')' AS detail
  FROM acc JOIN pr_ledger_c9_rows l ON l.path = acc.path AND l.merged = 1 AND l.blob = acc.blob
UNION ALL
SELECT 'external_same_bytes', acc.path, acc.seq, acc.basis, acc.credit_at,
    'receipt ' || o.seq || ' (' || q.state || ') landed the same bytes (' || COALESCE(q.landed_at, '?') || ', '
      || CASE WHEN q.landed_at IS NULL THEN 'unknown' WHEN q.landed_at >= acc.credit_at THEN 'after' ELSE 'before' END
      || ' the ' || CASE acc.basis WHEN 'live' THEN 'final credit' ELSE 'hypothetical credit' END || ')'
  FROM acc JOIN sub_receipts o ON o.path = acc.path AND o.seq != acc.seq AND o.git_blob = acc.blob
    JOIN sub_queue q ON q.seq = o.seq
      AND (q.state = 'landed' OR (q.state = 'accepted' AND (EXISTS (SELECT 1 FROM sub_accept a WHERE a.seq = q.seq AND a.mirror_state = 'done')
        OR (COALESCE(q.credit, '') IN ('owed', 'held', 'withheld', 'ok') AND q.landed_at IS NOT NULL))))
-- @check stats
-- what was audited (not a violation): the accepted rows per basis, the paths
SELECT 'stats' AS kind, NULL AS path, NULL AS seq, basis, NULL AS at, COUNT(*) || ' rows, ' || COUNT(DISTINCT path) || ' paths' AS detail
  FROM acc GROUP BY basis
UNION ALL
SELECT 'stats', NULL, NULL, basis, NULL, COUNT(*) || ' rows, ' || COUNT(DISTINCT path) || ' paths'
  FROM waiting GROUP BY basis
