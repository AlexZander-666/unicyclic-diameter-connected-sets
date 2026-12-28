# Sharp order thresholds for connected sets in unicyclic graphs of large diameter

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology

Version 1.0.0 · [AlexZander-666/unicyclic-diameter-connected-sets](https://github.com/AlexZander-666/unicyclic-diameter-connected-sets) · `github:AlexZander-666/unicyclic-diameter-connected-sets:v1.0.0`

## Theorem · `unicyclic-diameter-25`

For integers d >= 25 and n >= d+2 put m=n-d, e=d mod 2 and t=floor((d-1)/2). Among connected simple unicyclic graphs on n vertices of diameter d, the maximum number of nonempty connected induced vertex sets (singletons included) is (4d^2+14d+8-2e)/4 for m=2 and C+(2^(m-3)-1)H+m-3+e max(0,8-2^(m-2)) otherwise, where 4C=8d^2+18d-2-6(2t-d+3)^2 and 4H=7d^2+4d-3e. On a path 0,...,d, M(i,l) adds an internally disjoint path of length l from i to i+l and m-l leaves at i. Up to isomorphism the complete list of maximizers consists of M(t,2) at m=2, M(t,3) if m>=3 and (e=0 or m>=5), and M(t-1,3) if e=1 and 3<=m<=5. Every listed graph is admissible and attains the bound. The two entries for odd d and m=5 are nonisomorphic.

The new range addressed here is d ≥ 25 and m ≥ 3. The boundary m = 2 is included for completeness and was settled in Theorem 7 of [Dossou-Olory, Alghafri and Atindehou](https://arxiv.org/abs/2612.35778v1).

- [Manuscript, Theorem 1](https://github.com/AlexZander-666/unicyclic-diameter-connected-sets/blob/5c75bfa9a9f5b84af53b8382998cb42f841036ce/paper/main.pdf) and [source](https://github.com/AlexZander-666/unicyclic-diameter-connected-sets/blob/5c75bfa9a9f5b84af53b8382998cb42f841036ce/paper/main.tex)
- [Lean proof](https://github.com/AlexZander-666/unicyclic-diameter-connected-sets/blob/7d9da0ddf1fb2c4e8f8952ce11a41b2788b35528/lean/Claim.lean) with `Diameter102.Graph.verified : Diameter102.Graph.Original`
- [Graph specification](https://github.com/AlexZander-666/unicyclic-diameter-connected-sets/blob/7d9da0ddf1fb2c4e8f8952ce11a41b2788b35528/lean/Target.lean) and [eight times the maximum](https://github.com/AlexZander-666/unicyclic-diameter-connected-sets/blob/7d9da0ddf1fb2c4e8f8952ce11a41b2788b35528/lean/Formula.lean)
- [Local build record](https://github.com/AlexZander-666/unicyclic-diameter-connected-sets/blob/5c75bfa9a9f5b84af53b8382998cb42f841036ce/verification/run.json) and [kernel replay](https://github.com/AlexZander-666/unicyclic-diameter-connected-sets/blob/5c75bfa9a9f5b84af53b8382998cb42f841036ce/verification/kernel.log)

Bowen Zuo provided the ideas, decisions and methods. AI assisted with code writing and related tasks. See the manuscript for contributions and the repository README for licensing and reproduction.
