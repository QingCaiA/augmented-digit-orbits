"""Run with lake env python verify.py after fetching the pinned dependencies."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
SOURCES = [Path("Orbit") / (x + ".lean") for x in
           "Basic Defs Tail Spectrum Preimage Routing Phase Square Happy Periodic Powers".split()]
SOURCES.append(Path("Orbit.lean"))
if set(SOURCES[:-1]) != set(Path("Orbit").rglob("*.lean")):
    raise SystemExit("Source list differs from the checked module set")


def run(*args, env=None):
    print("$", " ".join(str(x) for x in args), flush=True)
    subprocess.run(args, env=env, check=True)
    print("exit 0", flush=True)


run("lean", "--version")
run("lake", "--version")
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|run_tac|elab|macro|opaque|set_option)\b|ofReduce(Bool|Nat)|sorryAx")
for src in SOURCES + [Path(x) for x in ("Audit.lean", "Replay.lean", "lean-toolchain",
                                      "lake-manifest.json", "lakefile.toml", "verify.py")]:
    data = src.read_bytes().replace(b"\r\n", b"\n")
    print(hashlib.sha256(data).hexdigest(), src.as_posix(), flush=True)
    if src in SOURCES and (match := bad.search(data.decode("utf8"))):
        raise SystemExit(f"Unexpected token in {src}: {match.group()}")
print("Source scan OK. SHA-256 above uses LF line endings.", flush=True)

with tempfile.TemporaryDirectory(prefix="recheck-", dir=".lake") as td:
    out = Path(td).resolve()
    (out / "Orbit").mkdir()
    # Prepend the isolated build and exclude old project output.
    env = os.environ.copy()
    paths = [p for p in env["LEAN_PATH"].split(os.pathsep) if p and
             Path(p).resolve() not in (ROOT, ROOT / ".lake/build/lib/lean")]
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)
    for src in SOURCES:
        dest = out / src.with_suffix(".olean")
        print(f"$ lean -DwarningAsError=true -o <fresh>/{src.with_suffix('.olean').as_posix()} "
              f"{src.as_posix()}", flush=True)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", dest, src],
                       check=True, env=env)
        print("exit 0", flush=True)
    run("lean", "-DwarningAsError=true", "Audit.lean", env=env)
    run("lean", "-DwarningAsError=true", "--run", "Replay.lean", env=env)
print("PASS", flush=True)
