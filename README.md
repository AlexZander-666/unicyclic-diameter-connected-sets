# Sharp order thresholds for connected sets in unicyclic graphs of large diameter

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Correspondence to Xiaojuan Luo.

For connected simple unicyclic graphs of diameter d ≥ 25 and order n ≥ d+2, we maximize the number of nonempty vertex sets inducing a connected graph. Singletons count. The six-cycle construction S is uniquely optimal from n = d+3 for even d and from n = d+6 for odd d. For odd d and n = d+5 there are exactly two optimal isomorphism classes.

[Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Graph definitions](lean/Target.lean) · [Proof](lean/Main.lean) · [Explicit formula](lean/Formula.lean) · [Combined theorem](lean/Claim.lean)

The question comes from [Dossou-Olory, Alghafri and Atindehou, arXiv:2612.35778v1](https://arxiv.org/abs/2612.35778v1), Table 2 and Remark 2. Their Theorem 7 already treats n = d+2, Theorem 21 gives eventual uniqueness, and Theorem 22 treats all orders through diameter 24. The uniform comparison here addresses d ≥ 25, n ≥ d+3. The proofs include the structural reduction and the core counts.

## Reproduction

Use Linux with Python 3.10 or newer, Git, Bash and the pinned Lean toolchain via elan. From a fresh checkout, run the following commands. The cache step requires network access. A matching local dependency cache can instead be placed at lean/.lake/packages, with its Git checkouts and compiled objects intact.

```sh
cd lean
lake exe cache get
bash replay.sh
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Claim
example : Diameter102.Graph.Original := Diameter102.Graph.verified
#print axioms Diameter102.Graph.verified
LEAN
```

The replay script requires the project build directory to be absent. When fetching dependencies with Lake, if the cache step creates a project build directory, move that directory outside the checkout before replay. Leave the dependency directories intact. The script rebuilds the local modules serially and checks the theorem types, axiom lists and Lean kernel replays. See [the build transcript](verification/build.log) and [kernel transcript](verification/kernel.log). To typeset the paper, run pdflatex twice on main.tex in paper/.

## Scope

All graphs are represented on Fin n. OneCycle compares edge sets of simple cycles independently of orientation or initial vertex. Connectedness of the induced graph includes nonemptiness. A model uses labels 0 through d for the diameter path, d+1 through d+ℓ−1 for the other arc, and all remaining vertices for the leaves. Four denotes Z or Q according to parity. T denotes the S′ construction, including Y at zero added leaves. Counts in the conclusions are multiplied by eight to work over integers.

[Spine](lean/Spine.lean), [Border](lean/Border.lean), [Ear](lean/Ear.lean) and [Embed](lean/Embed.lean) construct the extra arc using a shortest return after deleting its first edge. The proof of [nonisomorphism](lean/Tie.lean) uses the distinguished hub and a distance bound. These differ from the corresponding arguments in the paper. No external numerical certificate or result from the cited preprint is assumed in the Lean proof.

Bowen Zuo provided the ideas, decisions and methods. AI assisted with code writing and related tasks. Xiaojuan Luo supervised the research direction. The [Apache 2.0 license](LICENSE) applies to original software. The paper is copyright its authors, who reserve the rights to the text. Lean and mathlib are external dependencies under their respective licenses.

[Version 1.0.0 statement and fixed verification links](ANNOUNCEMENT.md)
