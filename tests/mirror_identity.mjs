// Snapshot the persisted acceptance before making a mirror report (never look it up when replaying that report).
export const mirrorAcceptances = (db, seqs) => seqs.map(seq => ({ seq, claim: null, hzKeyId: null, hzSeq: null, acceptedAt: 'missing',
  ...db.prepare('SELECT claim, hz_key_id AS hzKeyId, hz_seq AS hzSeq, accepted_at AS acceptedAt FROM sub_accept WHERE seq = ?').get(seq) }));
