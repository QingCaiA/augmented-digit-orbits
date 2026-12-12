# Verification record

Run date 2026-12-12. The [isolated-build transcript](lean.txt) includes the version output, SHA-256 hashes with line endings normalized to LF, every proof module, the public statements, axiom dependencies and kernel replay. The project was built in a separate directory on Windows x86-64 with Lean 4.19.0 (commit `6caaee842e94`) and Lake 5.0.0. The nine dependency checkouts matched [the lockfile](../lake-manifest.json). A local copy of a mathlib dependency cache was reused. No compiled project files are included in the release.

The [standard Lake build and second audit](lake.txt) also returned zero for all three commands. The public types and axiom reports agree with the isolated build.

## Repeat the checks

From a checkout with the [pinned Lean toolchain](../lean-toolchain), Git and Python 3 available, run

```sh
lake exe cache get
lake build Orbit
lake env python verify.py
```

The first command is a convenience for the external dependency cache. Keep the checked-in manifest. `verify.py` uses only the Python standard library. It stops on command failure and compiles each project source with warnings treated as errors, with a newly created output directory first on the search path and the normal project output path removed.

For a quicker repeat after a successful Lake build, run

```sh
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

## Results

| Check | Result |
|---|---|
| Build from sources into an empty project output directory | 11 proof modules and the import root compiled, exit 0 throughout |
| [Audit.lean](../Audit.lean) | All 43 named public theorem statements and their `#print axioms` reports, exit 0 |
| [Replay.lean](../Replay.lean) | 167 project constants accepted, including 140 theorem constants counting generated helpers, exit 0 |
| Dependency audit in the replayed environment | Every project constant checked. Only `propext`, `Classical.choice` and `Quot.sound` occur in the union |
| [verify.py](../verify.py) | PASS, exit 0 |

There are also eight source-level private theorems. Generated declarations account for the gap between source theorem counts and kernel theorem counts. The replay script reads the compiled modules as data, constructs a fresh environment importing their external dependencies only, checks that project names are absent and calls `Lean.Environment.replay`. It explicitly rejects project axioms and unsafe or partial declarations before replay, then walks transitive dependencies of every replayed constant. The audit checks the private lemmas even though they cannot be named as public imports.

Mathematical definitions are marked `noncomputable` where necessary to suppress auxiliary code-generation declarations such as unsafe recursive executors. Their bodies remain fully defined in Lean and are checked by the kernel. No numerical test is used to discharge a mathematical claim.

The trusted base includes the Lean kernel and the pinned imported dependencies. This replay checks this project's declarations in that base. It does not independently reimplement the kernel or reprove all of mathlib. Source scanning is a secondary check. The mathematical evidence comes from compiling and replaying the proofs. The hashes bind the transcript to the proof and verification inputs. Proof object order and generated names can affect transcript ordering on another machine.
