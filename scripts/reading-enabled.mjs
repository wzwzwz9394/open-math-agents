import { readFileSync } from "node:fs";
import { join } from "node:path";

// Match tools/review_vote.py. A pause alone cannot make the reading options available on GitHub.
export function readingEnabled(root) {
  try {
    const flag = readFileSync(join(root, ".github/statement-readings-enabled"), "utf8");
    if (flag !== "1" && flag !== "1\n") return false;
    const form = readFileSync(join(root, ".github/ISSUE_TEMPLATE/review-report.yml"));
    if (!form.equals(readFileSync(join(root, "docs/statement-reading-form.yml")))) return false;
    const lines = form.toString("utf8").split("\n");
    return lines[0] === "# statement-readings: enabled" &&
      lines.includes('        - "The formal statement says what its source says: I read both and I am sure (reading, for a problem without a proof here)"') &&
      lines.includes('        - "The formal statement seems to say what its source says: I read both but I am not sure (a second person should read it)"');
  } catch {
    return false;
  }
}
