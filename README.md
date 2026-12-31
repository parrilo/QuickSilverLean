# Lean certificates for randomized gradient descent

| Exponent | Theorem | Status |
|---|---|---|
| **1.36938** | `Rec.randomized_rate_1_36938` in `Upper/Main.lean` | **Proved: no hypotheses, no `sorry`** |
| **1.3638061** | `randomized_gd_rate_1_3638061` in `Rate1363.lean` | **Proved: no hypotheses, no `sorry`.** A simpler proof of a weaker rate |
| **Lower bound: every exponent > 3/2** | `Lower.three_halves` in `Lower/Law.lean` | **Proved: no hypotheses, no `sorry`, no `native_decide`** |
| **Lower bound: every exponent > 100000/66783 ≈ 1.497387** | `Lower.lower_bound_sharp` in `Lower/Sharp.lean` | **Proved: no hypotheses, no `sorry`** |

The upper bound statement is `RandomizedGDRate γ` in `Rate.lean`: there is a constant C and, for every horizon
T ≥ 1, one law on T nonnegative stepsizes, chosen before the objective, such that
E[f(x_T) − f(x*)] ≤ C‖x₀ − x*‖²/T^γ for every convex f with 1-Lipschitz gradient and minimizer
x*, in every finite dimension and from every start.

Trust: the axioms `propext`, `Classical.choice`, `Quot.sound`, plus `native_decide` (the Lean
compiler) for the finite checks on the data. Python only exports data.

## The exponent 1.36938

Source: [Jason's certificate of 29 December](../Jason/upper_bound/Dec29_CurrentUB_1.36938/README.md):
180 models, 87 labels and a price table. Lean proves the exponent 68469/50000 with some constant
and nonnegative steps. The constant 5/8 and the condition that every step is at least 1 are not
formalized.

| File in `Upper/` | Content |
|---|---|
| `Avg`, `Terminal`, `Core`, `Join` | The pointwise inequality of one rule and its average over independent draws |
| `Build`, `Fam`, `Rule`, `Finish` | Assembling a law, retries by finite iteration, paired rules, induction on the size |
| `Sparse`, `Poly`, `Check` | A proved checker: one polynomial identity and exact sparse elimination of graph Laplacians |
| `Move`, `Model`, `Pair` | Transfer to child labels, mixing of two endpoints, and the three kinds of model |
| `Price`, `Work` | The price function and the work inequality on every knot interval and below the first knot |
| `Read` | Parser and multipliers. Not trusted: everything it returns is checked |
| `Drive`, `Table`, `Files/`, `Main` | One theorem per model file, the cover of all labels and allowances, the final theorem |
| `Tests` | Corrupted multipliers, steps, weights and prices are rejected |

## The lower bounds

Source: [Jason's lower bound](../Jason/lower_bound/Dec29_CurrentLB_1.497387/README.md).

Proved: for every q > 100000/66783 and all large T there is one convex
f with 1-Lipschitz gradient, a minimizer x* and a start x₀ with ‖x₀ − x*‖ ≤ 1 such that
f(x_T) − f(x*) ≥ T^(−q) for **every** list of T nonnegative steps. The instance does not depend on
the steps, so the bound also holds for randomized schedules.

The proof has two halves. `Lower.realize` builds one convex function from a finite list of slopes.
`TimerLaw β` asks for finitely many weighted slope lists with a certain payoff on every list of
steps; it involves neither convexity nor gradient descent.

- **1/2 < β < 2/3** (`Law.lean`) gives every exponent above 3/2, with only the three standard axioms.
- **All β < 66783/100000** (`Sharp.lean`) gives every exponent above 100000/66783. This uses a
  coupling inequality and Jason's seven-bit table, with 32 densities and 128 potentials rounded to
  multiples of 2^-16. Eight `native_decide` checks verify the table in integer arithmetic with
  outward rounding. Lean certifies the value 0.023754; 0.0236995 is needed.

| File in `Lower/` | Content |
|---|---|
| `Realize`, `Reduction`, `Main` | From `TimerLaw` to a convex function and the lower bound |
| `Law`, `Large`, `Window`, `Gain` | The timer law below 2/3 |
| `Couple`, `CoupleScaled` | The coupling inequality |
| `TableData`, `Table`, `Tab*`, `Levels` | The table, its checker and soundness, and corrupted tables that are rejected |
| `Field*`, `Operators`, `Bounds`, `Setup`, `Sharp` | From the table to the timer law below 0.66783 |

`scripts/lower_export.py` writes the table; `scripts/lower_table_check.py` repeats the check in
Python and is not part of the proof.

## The exponent 1.3638061: a simpler proof of a weaker rate

The main result is 1.36938, which implies this rate. This proof is kept because it is much shorter
and easier to read: one random schedule with 368 stopping points, joined recursively.

Law and argument: [Jason's joining note](../Jason/Dec13_StrongerUB_1.3667/details/joining.md) and
its [368-stop law](../Jason/Dec13_StrongerUB_1.3667/details/law.json).

| File | Content |
|---|---|
| `GD.lean`, `Smooth.lean` | Telescoping, smooth interpolation, one step, binary join |
| `Templates.lean` | The 256 deterministic templates for small blocks |
| `Pointwise.lean` | For each realization of the whole tree, the averaged primitive dominates the node primitives. Terminal positions are merged into their weighted mean. The rest is one polynomial identity plus a PSD Laplacian, decided on exact data |
| `Joint.lean`, `Join.lean` | Independent draws at all nodes. Averaging the pointwise inequality proves the join sound |
| `Recursion.lean`, `Rate.lean`, `Main.lean` | Expected leaf count, conditioning on the length, padding, the rate |
| `Power.lean`, `Laplacian.lean` | Sound integer checks for a^β and for positive semidefiniteness |
| `Law1363.lean`, `Rate1363.lean` | The data, its finite checks and the final theorem |

Two simplifications relative to the note: a joint law of all nodes replaces the nested conditional
expectations, and the terminal comparison uses the mean point y directly, so the dense block of
terminal multipliers never appears.

`Tests.lean` confirms that corrupted data and a larger exponent are rejected.

## Build

```sh
lake exe cache get
lake build
```

To regenerate the data (needs the repository's Python checkers, standard library only):

```sh
python3 -B scripts/export_upper.py    # 1.36938, 64 MB in data/upper; optional model ids
python3 -B scripts/gen_upper.py       # 1.36938, writes Upper/Files and Upper/Main.lean
python3 -B scripts/export_law.py      # 1.3638061
```

`./check.sh GD Rate` recompiles single modules without scanning Mathlib.
