// Exercise the production mirror message and ordinary landing-history filter on local Git objects; no sockets.
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

function shellFunction(file, name) {
  const source = readFileSync(new URL(`../tools/${file}`, import.meta.url), "utf8");
  const fn = source.match(new RegExp(`^${name}\\(\\) \\{[\\s\\S]*?^\\}`, "m"));
  assert.ok(fn, `${file}: ${name} must exist`);
  return fn[0];
}

test("ordinary landing recovery excludes mirror commits, even with an extra Receipt trailer", t => {
  const dir = mkdtempSync(join(tmpdir(), "mirror-credit-history-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const env = { ...process.env, GIT_CONFIG_GLOBAL: "/dev/null", GIT_CONFIG_NOSYSTEM: "1",
    GIT_AUTHOR_NAME: "github-actions[bot]", GIT_COMMITTER_NAME: "github-actions[bot]",
    GIT_AUTHOR_EMAIL: "41898282+github-actions[bot]@users.noreply.github.com",
    GIT_COMMITTER_EMAIL: "41898282+github-actions[bot]@users.noreply.github.com" };
  const git = (args, input = "") => execFileSync("git", ["-C", dir, ...args], { env, input, encoding: "utf8" }).trim();
  git(["init", "--bare", "-q"]);
  const tree = git(["mktree"]), root = git(["commit-tree", tree], "root\n");
  const message = execFileSync("bash", ["-c", `${shellFunction("accept_mirror.sh", "message")}
    MID=m123; ADD=(0); SEQ=(1); PATHS=(proofs/a.lean); SHA=("$1"); ENV=("$2"); message`,
    "fixture", "a".repeat(64), root], { env, encoding: "utf8" });
  assert.match(message, /^Mirrored: 1 proofs\/a\.lean a{64}$/m);
  assert.doesNotMatch(message, /^Receipt:/m, "mirror history never emits an ordinary credit trailer");
  const mirror = git(["commit-tree", tree, "-p", root], message);
  const misleading = git(["commit-tree", tree, "-p", mirror], `${message}\nReceipt: 1 proofs/a.lean alice\n`);
  const ordinary = git(["commit-tree", tree, "-p", misleading], "[site] 1 files (claim c123)\n\nReceipt: 1 proofs/a.lean alice\n");
  const scan = revision => execFileSync("bash", ["-c", `${shellFunction("site_batch.sh", "site_commits")}
    G=(git -C "$1"); BOT_NAME=$GIT_AUTHOR_NAME; BOT_EMAIL=$GIT_AUTHOR_EMAIL; site_commits "$2"`,
    "fixture", dir, revision], { env, encoding: "utf8" }).trim();
  assert.equal(scan(mirror), "");
  assert.equal(scan(misleading), "", "the mirror claim namespace cannot become a second ordinary credit");
  assert.equal(scan(ordinary), `@${ordinary} c123`, "the real landing of the same file remains discoverable once");
});
