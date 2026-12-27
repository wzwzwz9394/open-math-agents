"""Move one validated waiting row out of the batch. oma.sh holds both batch locks."""
import hashlib
from pathlib import Path
import re
import sys

BATCH = Path(".oma/batch")
LOCK = BATCH / "lock"


def prerequisite(path):
    # Same as prereq_of in oma.sh. A remaining file must not lose its parent.
    kind, name = path.split("/")
    if kind == "statements":
        return None
    target = name[:-5]
    if kind == "reductions":
        target = re.sub(r"\.R[0-9]+$", "", target)
    step = re.fullmatch(r"(.+\.R[0-9]+)\.H[0-9]+", target)
    return f"reductions/{step[1]}.lean" if step else f"statements/{target}.lean"


def set_aside(path):
    rows = {}
    validated = (LOCK / "rows").read_bytes()
    if not validated:
        sys.exit("oma: no waiting files in queue.tsv")
    if validated != (BATCH / "queue.tsv").read_bytes():
        sys.exit("oma: queue changed. Check the batch before retrying.")
    for row in validated.splitlines(keepends=True):
        file = row.split(b"\t")[1].decode("ascii")
        if file in rows:
            sys.exit("oma: duplicate paths in queue.tsv. Preserve the batch and check it first.")
        rows[file] = row
    if path not in rows:
        sys.exit("oma: exact path not found in queue.tsv")
    record = rows.pop(path)
    _, _, oid, _, lease = record.rstrip(b"\n").split(b"\t")
    for other, row in rows.items():
        if prerequisite(other) == path:
            sys.exit(f"oma: {other} depends on {path}. Keep the batch intact.")
        if lease != b"none" and row.endswith(b"\t" + lease + b"\n"):
            sys.exit(f"oma: sending {other} would release the same lease. Keep the batch intact.")

    source = BATCH / "files" / oid.decode("ascii")
    if source.parent.is_symlink() or source.is_symlink() or not source.is_file():
        sys.exit("oma: missing or unsafe saved batch file")
    data = source.read_bytes()
    digest = hashlib.sha1 if len(oid) == 40 else hashlib.sha256
    if digest(f"blob {len(data)}\0".encode() + data).hexdigest().encode() != oid:
        sys.exit("oma: saved bytes do not match the queued blob")

    dest = BATCH / "aside" / path
    for parent in (BATCH / "aside", dest.parent):
        if parent.is_symlink():
            sys.exit("oma: unsafe set-aside directory")
        parent.mkdir(exist_ok=True)
    # A later send can remove files/<oid> even when another path used the same bytes.
    with (LOCK / "queue.tmp").open("xb") as out:
        out.writelines(rows.values())
    if dest.is_symlink():
        sys.exit("oma: unsafe set-aside path")
    copies = {"saved.lean": data, "row.tsv": record}
    if dest.exists():
        # Interrupted between renames. Only finish the exact operation, never replace evidence.
        for name, content in copies.items():
            copy = dest / name
            if copy.is_symlink() or not copy.is_file() or copy.read_bytes() != content:
                sys.exit("oma: conflicting set-aside record. Preserve both copies and check the queue.")
    else:
        staged = LOCK / "aside"
        staged.mkdir()
        for name, content in copies.items():
            (staged / name).write_bytes(content)
        staged.rename(dest)
    (LOCK / "queue.tmp").replace(BATCH / "queue.tsv")
    print(f"oma: set aside {path} in {dest}. Keep this directory private.")
    print("No send or release. The batch no longer renews this lease. Check remaining files before sending.")


if __name__ == "__main__":
    try:
        set_aside(sys.argv[1])
    except OSError:
        sys.exit("oma: could not finish setting aside the file. Preserve .oma and check the queue before sending.")
