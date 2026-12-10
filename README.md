# O1: Unconditional Nonexistence of Autonomous Scalar 4D BHCC Polynomials

Standalone Lean 4 formalization & manuscript package exported from `ddg` at commit `81c81e4d3` (`pre-prune-4.35` lineage).

- **Modules:** 2,228 Lean 4 files (2,211,152 LOC, zero missing local imports)
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Paper:** see `paper/`

## Module breakdown
- `IntegrableSystems/BHCC/`: 2135 modules
- `IntegrableSystems/Classification/`: 64 modules
- `IntegrableSystems/Simplex/`: 14 modules
- `IntegrableSystems/Algebra/`: 7 modules
- `IntegrableSystems/Cube/`: 3 modules
- `IntegrableSystems/Geometry/`: 3 modules
- `IntegrableSystems/Examples/`: 2 modules

## Build & verify
```bash
lake exe cache get
lake build O1BHCC
```

### Flagship targets
- `lake build IntegrableSystems.BHCC.GlobalO1.O1Main`
- `lake build IntegrableSystems.BHCC.Quadric.QuadricMain`
- `lake build IntegrableSystems.BHCC.AllMinusAllDeg.Main`
- `lake build IntegrableSystems.BHCC.ConjectureA.Main`
