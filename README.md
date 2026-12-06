# Rubik's Cube Solver — WASM Two-Phase (Dec 6 run)

A two-phase (Kociemba-style) Rubik's Cube solver whose search core is
compiled to WebAssembly with AssemblyScript, driven by a thin Node.js
wrapper. Built from scratch for the make.fun Dec 6, 2026 run.

## How it works

- **Two-phase search**: phase 1 reaches the subgroup
  G1 = `<U,D,R2,L2,F2,B2>` (all corners/edges oriented, middle-slice edges
  in the slice); phase 2 solves inside G1. Coordinates are
  twist / flip / slice / corner-perm / edge-perm / slice-perm, with
  pruning tables built at startup by BFS (including two combined tables,
  flip×slice and twist×slice, for a tighter phase-1 heuristic).
- **Six orientations**: the search runs on all three axes (UD, RL, FB) and
  on both the cube and its inverse (the min2phase / Kociemba
  6-orientation design), keeping the shortest solution. Every mapped-back
  solution is replayed on the original cube and only accepted if it
  solves it.
- **WebAssembly**: the whole search core (`src/solver.ts`) is compiled
  with AssemblyScript to `solver.wasm` (stub runtime, no GC pauses).
  One WASM call per cube, whole search inside WASM. `main.ts` only
  parses facelets, loads the `.wasm`, and writes `solution.txt`.
- **Deterministic**: a fixed node budget (80,000,000 per cube, shared by
  all six orientations, with a per-depth-level cap), never the wall
  clock, so two runs are byte-identical.

## Verified results (grade-local, `--driver process`)

- Practice score **702,992** (all 10 answered, passed 1). Per-instance:
  767,313 / 592,000 / 650,000 / 592,000 / 767,313 / 592,000 / 712,000 /
  755,556 / 698,615 / 903,125. Mean solution length 19.0 moves.
- Wall times: execution 1 **14.5 s**, execution 2 **14.4 s** (slowest 24%
  of the 60 s budget, inside a third, per the kit's guidance).
- Deterministic: L1 regrade reproduced byte for byte.
- Fresh sets (kit generator, 2 random seeds): **671,440** and **712,450**,
  all 10 solved on each, ~14 s / ~13 s.
- Beats the house baseline (two-phase 1.0.0, 585,405) by +117,587.
- Repo size: 45,347 bytes over 6 files (cap 1 MiB).

Comparison with the pure-TypeScript solver (same algorithm, 40M budget):
698,131 at 14.7 s / 15.6 s. The WASM version is ~2.5x faster per node
(AssemblyScript stub runtime, ~48M nodes/sec vs ~28M), which lets it
run an 80M node budget in the same time — worth +4,861 points. The
two-phase design plateaus around 700k even at much larger budgets, so
reaching 750k+ would need a fundamentally stronger (near-optimal)
search, not more nodes.

## Files

- `main.ts` — Node 22 entrypoint (stdlib only): I/O + WASM loading.
- `solver.wasm` — compiled search core (AssemblyScript, stub runtime).
- `src/solver.ts` — the AssemblyScript source the `.wasm` is built from.
- `LICENSE` — MIT.
- `.makefun/owner.json` — wallet claim file.

## Building the `.wasm` (for reference; the shipped binary is used at runtime)

```
npm install assemblyscript
npx asc src/solver.ts --outFile solver.wasm --target release \
  --initialMemory 512 --maximumMemory 1024 --optimize --noAssert \
  --runtime stub
```

## License

MIT — see `LICENSE`.
