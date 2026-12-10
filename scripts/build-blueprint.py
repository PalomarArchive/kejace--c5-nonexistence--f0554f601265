#!/usr/bin/env python3
"""Generate hgraph Blueprint JSON files and index.html for the C5 nonexistence project."""
import hashlib, json, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BP = ROOT / 'site' / 'blueprint'
C5 = BP / 'c5'

THEME = {
    "accent": "#1e3a5f", "accentDark": "#152840",
    "gradientFrom": "#eef4fa", "gradientTo": "#ecf1f9",
    "pillBg": "#eef4fa", "pillText": "#1e3a5f"
}

def nid(label):
    return hashlib.sha256(label.encode()).hexdigest()[:12]

# ---------------------------------------------------------------------------
# Node definitions
# ---------------------------------------------------------------------------
# Each node: (label, kind, title, chapter_idx, body, lean_list, dep_labels)
# lean_list: list of (name, file) pairs — only verified declarations
# dep_labels: list of labels this node uses
# ---------------------------------------------------------------------------

CHAPTERS = [
    "Introduction",
    "Cube equations, five-cube consistency, and essentiality",
    "Boundary examples and necessary structure",
    "All-degree reduction and corner-reversal duality",
    "Four general elimination methods",
    "Singular orbit elimination",
    "Named families and published candidates",
    "Global assembly",
]

NODES = [
    # Chapter 0: Introduction
    ("prob:o1", "problem", "Four-cube consistency problem", 0,
     r"Over a field $\mathbb{K}$, determine whether there exists a polynomial "
     r"$P\in\mathbb{K}[X_v:v\in V_4]$ satisfying essential five-cube consistency ($\mathrm{EC}_5$), "
     r"and establish its structural obstructions.",
     [],
     []),

    ("thm:main-o1", "theorem", "Unconditional nonexistence of essential scalar five-cube consistent equations", 0,
     r"Let $\mathbb{K}$ be an algebraically closed field of characteristic zero. Then no "
     r"polynomial $P\in\mathbb{K}[X_v:v\in V_4]$ is essentially five-cube consistent ($\mathrm{EC}_5$).",
     [("IntegrableSystems.BHCC.GlobalO1.no_bhcc_poly",
       "IntegrableSystems/BHCC/GlobalO1/O1Main.lean"),
      ("IntegrableSystems.BHCC.GlobalO1.not_isBHCCPoly",
       "IntegrableSystems/BHCC/GlobalO1/O1Main.lean")],
     ["def:bhcc", "thm:constbg", "thm:branch1", "thm:dpv-duality",
      "thm:method-e1", "thm:method-e2", "thm:global-master",
      "cert:sing0-offcore", "cert:sing01-cell", "cert:sing02-cell",
      "thm:singw3z", "thm:sing12", "thm:sing0", "thm:sing1"]),

    ("thm:symmetric", "theorem", "Affine sum equation is five-cube consistent (trivial positive)", 0,
     r"Over every infinite field, the affine equation $b\sum_v u_v + c = 0$ ($b\ne 0$) "
     r"is five-cube consistent on all initial data.",
     [],
     ["def:consistent5"]),

    ("prop:four-cell-reduction", "proposition", "Reduction to four singular support orbits", 0,
     r"Over any algebraically closed field $\mathbb{K}$ of characteristic zero, "
     r"the global reductions together with the elimination of six nonempty support orbits "
     r"$\{0,1,2,3\}$, $\{0,2,3\}$, $\{1,2,3\}$, $\{0,3\}$, $\{0,2\}$, and $\{0,1\}$ "
     r"(plus the subcases $G\equiv 0$ and $W_3=W_2=0$) reduce Problem~\ref{prob:o1} "
     r"to four remaining singular support orbits: $\{1,2\}$, $\{0\}$, $\{1\}$, and $W_3=0$ "
     r"with nonzero weight-$2$ gradient.",
     [],
     ["thm:constbg", "thm:branch1", "thm:dpv-duality", "thm:world1",
      "prop:sing-direct"]),

    # Chapter 1: Cube equations, five-cube consistency, and essentiality
    ("def:vertex", "definition", "Four-cube vertex, weight, and configuration", 1,
     r"The four-cube $V_4=\{0,1\}^4$ has $16$ vertices $v=(v_0,v_1,v_2,v_3)\in\{0,1\}^4$. "
     r"The \emph{weight} of $v$ is $|v|=\sum_i v_i$. A \emph{configuration} on $V_4$ over "
     r"a field $\mathbb{K}$ is a function $f:V_4\to\mathbb{K}$.",
     [("IntegrableSystems.BHCC.Cube.Vertex", "Challenge.lean"),
      ("IntegrableSystems.BHCC.Cube.weight", "Challenge.lean")],
     []),

    ("def:equation", "definition", "Scalar four-cube equation and multiaffinity", 1,
     r"A \emph{scalar four-cube equation} is a polynomial $Q\in\mathbb{K}[X_v:v\in V_4]$. "
     r"It is \emph{multiaffine} if $\deg_{X_v} Q\le 1$ for every $v\in V_4$. "
     r"An autonomous equation places the same $Q$ on every four-face of a higher cube.",
     [("IntegrableSystems.BHCC.Cube.Equation", "Challenge.lean")],
     ["def:vertex"]),

    ("def:consistent5", "definition", "Five-cube consistency", 1,
     r"A polynomial $Q\in\mathbb{K}[X_v:v\in V_4]$ satisfies $\operatorname{Consistent5}(Q)$ if "
     r"there exists a polynomial $g\in\mathbb{K}[y]$ on the $26$ initial data, not identically zero, "
     r"such that every initial datum $y$ with $g(y)\ne 0$ admits a unique completion on "
     r"the remaining six vertices of $V_5$ satisfying all ten four-face equations.",
     [("IntegrableSystems.BHCC.Consistent5", "Challenge.lean"),
      ("IntegrableSystems.BHCC.Cube.ConsistentOn", "Challenge.lean")],
     ["def:equation"]),

    ("thm:pivot", "theorem", "Exact pivot criterion for five-cube consistency", 1,
     r"Let $\mathbb{K}$ be an infinite field and $Q$ multiaffine. Then "
     r"$\operatorname{Consistent5}(Q)$ holds if and only if all five lower slopes "
     r"$A_m$ are nonzero polynomials and there exists a pivot $k\in\{0,\dots,4\}$ with "
     r"$\hat A_k\ne 0$ and $\operatorname{cross}_{ik}(Q)=0$ for every $i$.",
     [],
     ["def:consistent5"]),

    ("def:admissible", "definition", "Admissible data and genericity", 1,
     r"An \emph{admissibility polynomial} for $Q$ at vertex $v$ is a polynomial "
     r"$g_v\in\mathbb{K}[X_w:w\ne v]$ such that whenever $g_v(u)\ne 0$, the equation $Q(u)=0$ "
     r"has a unique solution $u_v$. An \emph{admissible family} $A=\{g_v\}_{v\in V_4}$ supplies "
     r"such a polynomial at every vertex. The domain $D_A$ is \emph{generic in} $\{Q=0\}$ if "
     r"$\{Q=0\}\cap D_A\ne\emptyset$ and every principal Zariski-open set meeting $\{Q=0\}$ also "
     r"meets $\{Q=0\}\cap D_A$.",
     [("IntegrableSystems.BHCC.AdmissibleData", "Challenge.lean"),
      ("IntegrableSystems.BHCC.GenericIn", "Challenge.lean")],
     ["def:equation"]),

    ("def:bhcc", "definition", "Essential five-cube consistency (IsBHCCPoly)", 1,
     r"A polynomial $P\in\mathbb{K}[X_v:v\in V_4]$ satisfies $\mathrm{EC}_5$ (\texttt{IsBHCCPoly}) if: "
     r"(i) $P$ is absolutely irreducible; "
     r"(ii) there exists an admissible family $A$ whose domain $D_A$ is generic in $\{P=0\}$; "
     r"(iii) $\operatorname{Consistent5}(P)$ holds; "
     r"(iv) \emph{E1-edge} (no potential reduction along any direction) and "
     r"\emph{E3-core} (no parity-wise Möbius linearization) hold with respect to $A$.",
     [("IntegrableSystems.BHCC.IsBHCCPoly", "Challenge.lean"),
      ("IntegrableSystems.BHCC.E1Edge", "Challenge.lean"),
      ("IntegrableSystems.BHCC.E3Core", "Challenge.lean")],
     ["def:consistent5", "def:admissible", "def:equation"]),

    ("prop:multiaffine", "proposition", "Automatic multiaffinity: every ECfive polynomial has total degree ≤ 16", 1,
     r"Over any algebraically closed field $\mathbb{K}$ of characteristic zero, "
     r"every $\mathrm{EC}_5$ polynomial satisfies $\deg_{X_v} P = 1$ for all $v\in V_4$; "
     r"hence every $\mathrm{EC}_5$ polynomial is multiaffine of total degree $d\le 16$.",
     [("IntegrableSystems.BHCC.GlobalO1.AllDegDefs.totalDegree_le_sixteen_of_isMultiAffine",
       "IntegrableSystems/BHCC/GlobalO1/AllDegDefs.lean"),
      ("IntegrableSystems.BHCC.GlobalO1.AllDegDefs.allDegCandidate_of_isBHCCPoly",
       "IntegrableSystems/BHCC/GlobalO1/AllDegDefs.lean")],
     ["def:bhcc"]),

    ("thm:isBHCCPoly-canonical", "theorem", "ECfive is equivalent to its canonical multiaffine form", 1,
     r"Over an algebraically closed field $\mathbb{K}$ of characteristic zero, "
     r"$\mathrm{EC}_5(P)$ is equivalent to a canonical multiaffine formulation "
     r"involving generic solvability, E1-edge, and E3-core on the transported admissible domain.",
     [("IntegrableSystems.BHCC.AdmissibleGeneric.isBHCCPoly_iff_canonical",
       "IntegrableSystems/BHCC/AdmissibleGeneric.lean")],
     ["def:bhcc"]),

    # Chapter 2: Boundary examples and necessary structure
    ("prop:mmd", "proposition", "Multiplicative mixed difference violates E1-edge", 2,
     r"Over every infinite field, the multiplicative mixed difference "
     r"$\prod_{|v|\,\mathrm{even}} u_v = \prod_{|v|\,\mathrm{odd}} u_v$ "
     r"is five-cube consistent but does not satisfy $\mathrm{EC}_5$: "
     r"edge ratios $r_w = u_{i=1,w}/u_{i=0,w}$ yield an eight-variable potential reduction, "
     r"violating E1-edge.",
     [],
     ["def:bhcc", "def:consistent5"]),

    ("thm:no-affine", "theorem", "No affine polynomial satisfies ECfive", 2,
     r"Every affine equation $\sum_{v\in V_4} c_v u_v + c = 0$ fails E3-core "
     r"and hence fails $\mathrm{EC}_5$.",
     [("IntegrableSystems.BHCC.AffineExclusion.not_isBHCCPoly_of_affine",
       "IntegrableSystems/BHCC/AffineExclusion.lean"),
      ("IntegrableSystems.BHCC.AffineExclusion.not_e3Core_of_affine",
       "IntegrableSystems/BHCC/AffineExclusion.lean")],
     ["def:bhcc"]),

    ("thm:lattice", "theorem", "Causal lattice extension", 2,
     r"If initial data are prescribed on the coordinate three-skeleton of $\mathbb{N}^5$, "
     r"$Q$ is forward consistent, and the recursive construction keeps all solving pivots nonzero, "
     r"then solving one admissible four-face per lattice point produces a unique field "
     r"satisfying $Q=0$ on every admissible four-face of $\mathbb{N}^5$.",
     [("IntegrableSystems.BHCC.AffineSourceDefects.face_completed",
       "IntegrableSystems/BHCC/AffineSourceDefects.lean"),
      ("IntegrableSystems.BHCC.AffineSourceDefects.ideal_completed",
       "IntegrableSystems/BHCC/AffineSourceDefects.lean")],
     ["def:consistent5"]),

    ("thm:jacobian", "theorem", "Tangent space has dimension 26 and Jacobian rank is 6", 2,
     r"At any regular five-cube background $b\in\mathbb{K}^{32}$ satisfying the five lower "
     r"faces and one upper face, every variation of the $26$ initial values extends uniquely "
     r"to a tangent vector of all ten face equations. The tangent space has dimension~$26$, "
     r"the $10\times 32$ face Jacobian has rank exactly~$6$, and its rows satisfy "
     r"exactly~$4$ independent linear relations.",
     [("IntegrableSystems.BHCC.AffineSourceJacobian.jacobian_rank",
       "IntegrableSystems/BHCC/AffineSourceJacobian.lean"),
      ("IntegrableSystems.BHCC.AffineSourceJacobian.tangent_finrank",
       "IntegrableSystems/BHCC/AffineSourceJacobian.lean"),
      ("IntegrableSystems.BHCC.AffineSourceJacobian.relation_finrank",
       "IntegrableSystems/BHCC/AffineSourceJacobian.lean")],
     ["def:consistent5"]),

    ("thm:defects", "theorem", "Four defect relations at every formal order", 2,
     r"For any formal five-cube $x\in\mathbb{K}[[\varepsilon]]^{32}$ with regular background "
     r"whose five lower faces and one upper face vanish below order $N>0$, the four background "
     r"row relations annihilate the order-$N$ coefficients of the ten face residuals.",
     [("IntegrableSystems.BHCC.AffineSourceJacobian.four_defect_relations",
       "IntegrableSystems/BHCC/AffineSourceJacobian.lean"),
      ("IntegrableSystems.BHCC.AffineSourceDefects.defect_of_mem_span",
       "IntegrableSystems/BHCC/AffineSourceDefects.lean")],
     ["thm:jacobian"]),

    ("thm:tangent", "theorem", "Tangent space completion exists and is unique", 2,
     r"At every regular five-cube background, every assignment of tangent vectors to the "
     r"$26$ initial coordinates extends to a unique tangent vector of all ten face equations.",
     [("IntegrableSystems.BHCC.AffineSourceJacobian.tangent_completion",
       "IntegrableSystems/BHCC/AffineSourceJacobian.lean"),
      ("IntegrableSystems.BHCC.AffineSourceJacobian.tangent_exists",
       "IntegrableSystems/BHCC/AffineSourceJacobian.lean"),
      ("IntegrableSystems.BHCC.AffineSourceJacobian.tangent_unique",
       "IntegrableSystems/BHCC/AffineSourceJacobian.lean")],
     ["thm:jacobian"]),

    # Chapter 3: All-degree reduction and corner-reversal duality
    ("thm:constbg", "theorem", "No regular constant root in any degree", 3,
     r"No $\mathrm{EC}_5$ polynomial $P$ of any degree $d\le 16$ admits a regular constant "
     r"root (a scalar $c\in\mathbb{K}$ with $P(c,\dots,c)=0$ and $(\partial_t P)(c,\dots,c)\ne 0$).",
     [("IntegrableSystems.BHCC.GlobalO1.ConstBgComplete.not_hasRegularConstantRoot_of_isBHCCPoly",
       "IntegrableSystems/BHCC/GlobalO1/ConstBgComplete.lean")],
     ["cert:sign-corners", "cert:all-minus", "thm:constbg-hyp"]),

    ("thm:constbg-hyp", "theorem", "Regular constant root exclusion hypothesis is unconditional", 3,
     r"The all-degree regular constant root exclusion hypothesis holds unconditionally: "
     r"$\operatorname{RegConstRootExclusionHyp}(\mathbb{K})$ is true for every algebraically "
     r"closed field $\mathbb{K}$ of characteristic zero.",
     [("IntegrableSystems.BHCC.GlobalO1.ConstBgComplete.regConstRootExclusionHyp",
       "IntegrableSystems/BHCC/GlobalO1/ConstBgComplete.lean")],
     ["cert:sign-corners", "cert:all-minus"]),

    ("cert:sign-corners", "theorem", "Sign-corner exclusion families (D3–D8, SignCornersAllDeg)", 3,
     r"The sign-corner strata $r\in\{\pm 1\}^4$ of the Segre gradient at a regular constant "
     r"root are excluded in all degrees $d\le 16$ by the families of algebraic certificates "
     r"D3--D8 (\texttt{AllDegConstBg/Certs}) and \texttt{SignCornersAllDeg}: "
     r"consistent survivors in sign-corner strata lie in a one-parameter Möbius group family "
     r"and violate E1-edge.",
     [],
     ["def:bhcc"]),

    ("cert:all-minus", "theorem", "Open Segre 4-torus all-degree exclusion (AllMinusAllDeg)", 3,
     r"The open Segre $4$-torus $(\mathbb{K}^\times)^4\setminus\{\pm 1\}^4$ of Segre gradients "
     r"at a regular constant root is excluded in all degrees $d\le 16$ by the \texttt{AllMinusAllDeg} "
     r"certificate families, which perform multiaffine layer-degree exhaustion across the full torus.",
     [],
     ["def:bhcc"]),

    ("thm:branch1", "theorem", "Branch I exclusion (Δ≠0)", 3,
     r"No $\mathrm{EC}_5$ polynomial $P$ of any degree $d\le 16$ satisfies $\Delta\ne 0$, "
     r"where $\Delta=\alpha\delta-\beta\gamma$ is the all-degree endpoint discriminant of "
     r"the Hamming-layer profile polynomial $F=P(Lx)$.",
     [("IntegrableSystems.BHCC.GlobalO1Branch1.Branch1Main.not_isBHCCPoly_of_allDegDisc_ne_zero",
       "IntegrableSystems/BHCC/GlobalO1Branch1/Branch1Main.lean")],
     ["cert:diag-corner", "cert:level-ideal", "cert:level-inf", "thm:constbg"]),

    ("def:branching", "definition", "Branch II, layer split, World I/II dichotomy", 3,
     r"With $\Delta=0$, the layer polynomial $F$ splits: either $F\equiv 0$ (vanishing layer) "
     r"or $F\not\equiv 0$ (nonzero split layer, $\alpha\ne 0$). The weight-$1$ layer Wronskian "
     r"$W_0(Q)=\alpha\,\partial_{x_1}\beta - \beta\,\partial_{x_1}\alpha$ partitions "
     r"nonzero-layer Branch~II into \emph{World~I} ($W_0\ne 0$, one-step jet rank cascade) "
     r"and \emph{World~II} ($W_0=W_0(\mathrm{REV}\,Q)=0$, independent of $x_1$).",
     [],
     ["def:equation", "def:consistent5"]),

    ("def:sing-dpv", "definition", "Corner reversal, finite singular stratum, and double-pole-vanishing strata", 3,
     r"The \emph{corner reversal} $\mathrm{REV}(Q)$ replaces each $X_v$ by $X_{\mathbf{1}-v}$. "
     r"The \emph{finite singular stratum} ($\mathrm{Sing}$) consists of World~II polynomials "
     r"whose upper layered point lies in the indeterminacy locus $I=\{A=B=0\}$ with all $2\times 2$ "
     r"bottom/weight-$2$ layered gradient minors vanishing on generic pole triples. "
     r"The \emph{double-pole-vanishing strata} $\mathrm{DPV}_r$ ($r\ge 1$) are World~II "
     r"polynomials with minimal bottom-top vanishing order $r$ under corner reversal.",
     [],
     ["def:branching"]),

    ("thm:dpv-duality", "theorem", "Corner-reversal duality: DPV_{r≥2} ⊂ Sing", 3,
     r"If $Q$ belongs to the double-pole-vanishing stratum $\mathrm{DPV}_r$ with minimal "
     r"bottom-top order $r\ge 2$, then its corner reversal $\mathrm{REV}\,Q$ belongs to "
     r"the finite singular stratum $\mathrm{Sing}$.",
     [],
     ["def:sing-dpv", "thm:world1"]),

    ("thm:world1", "theorem", "World I exclusion via one-step jet rank cascade", 3,
     r"No $\mathrm{EC}_5$ polynomial satisfies $W_0(Q)\ne 0$ (World~I condition). "
     r"The jet rank cascade $\mathrm{rank}\ge 2\to\mathrm{rank}\,1\to\mathrm{rank}\,0$ "
     r"unconditionally eliminates all World~I configurations in degrees $d\le 16$.",
     [("IntegrableSystems.BHCC.GlobalO1Branch2.OneStepWorldIRank0AllDeg.not_worldI_of_isBHCCPoly",
       "IntegrableSystems/BHCC/GlobalO1Branch2/OneStepWorldIRank0AllDeg.lean")],
     ["def:branching", "def:bhcc"]),

    ("thm:global-unconditional", "theorem", "Global unconditional reduction from ECfive", 3,
     r"The all-degree reduction pipeline is complete: starting from any $\mathrm{EC}_5$ "
     r"polynomial $P$ over an algebraically closed field of characteristic zero, "
     r"eliminating regular constant roots, Branch~I ($\Delta\ne 0$), vanishing layer "
     r"($F\equiv 0$), and World~I ($W_0\ne 0$) reduces the problem to the ten "
     r"singular weight-$3$ support orbits in the finite singular stratum $\mathrm{Sing}$.",
     [("IntegrableSystems.BHCC.GlobalO1.ConstBgComplete.global_o1_unconditional_reduction",
       "IntegrableSystems/BHCC/GlobalO1/ConstBgComplete.lean")],
     ["thm:constbg", "thm:branch1", "thm:world1", "thm:branch2-flevel", "def:sing-dpv"]),

    # Chapter 4: Four general elimination methods
    ("thm:method-e1", "theorem", "Dead-slot propagation on S1 (Method E1)", 4,
     r"For every irreducible, full-support, multiaffine, five-cube consistent polynomial $Q$ "
     r"over an infinite field, if $l_0$ is dead on the collapse locus $S_1$ "
     r"(i.e., the Wronskian $W_{l_0}$ vanishes identically on $S_1$), then all eight slots "
     r"$b, s_0, w_{01}, w_{02}, w_{03}, l_1, l_2, l_3$ are dead on $S_1$.",
     [],
     ["def:equation", "def:consistent5"]),

    ("thm:method-e2", "theorem", "Unit transfer and adjacent-swap links (Methods U and S)", 4,
     r"Let $y_0$ be a regular layered datum with $Y_0=\Psi_c(y_0)\in I$. "
     r"(a) \emph{Unit transfer:} If face $c_0$ is onto at $y_0$, then for every nonzero "
     r"pencil member the same scalar $e_d$ controls all face images. "
     r"(b) \emph{Adjacent-swap dichotomy:} On $\Delta_{c,c+1}$, either faces $c$ and $c+1$ "
     r"are linked ($G_c=G_{c+1}$) or swap collapse occurs ($\Delta_{c,c+1}\subset Z$). "
     r"First-order link criteria L1--L3 rule out swap collapse.",
     [],
     ["thm:method-e1", "def:consistent5"]),

    ("thm:method-r", "theorem", "Regularity cascades with hyperplane rational rigidity (Method R)", 4,
     r"If the indeterminacy locus $I=\{A=B=0\}$ is tangentially foliated by level hyperplanes, "
     r"iterating the face map regularity cascade forces all auxiliary structure to collapse, "
     r"contradicting irreducibility or full support. This is used to eliminate "
     r"Branch~I mixed-sign and $3$-torus configurations.",
     [],
     ["def:bhcc", "def:consistent5"]),

    ("thm:method-b", "theorem", "Indeterminacy bootstraps with coordinate-field intersections (Method B)", 4,
     r"When a residual candidate $P$ has all faces mapping into an indeterminacy locus $I$, "
     r"iterating the bootstrap: face images fall in $I$, coordinate hyperplane intersections "
     r"restrict $A$ and $B$, forcing them to share a factor. Combined with absolute "
     r"irreducibility this gives a contradiction.",
     [],
     ["def:bhcc"]),

    ("thm:method-l", "theorem", "Multiaffine layer-degree exhaustion (Method L)", 4,
     r"For arbitrary degree $d\le 16$, the layer polynomial $F(x_0,x_1,x_2,x_3,x_4)=P(Lx)$ "
     r"splits as $\alpha x_0 x_4 + \beta x_0 + \gamma x_4 + \delta$. Multiaffine degree "
     r"exhaustion in each layer variable $x_i$ successively pins down all coefficients, "
     r"used to eliminate open Segre torus and all-degree level strata.",
     [],
     ["def:bhcc", "def:branching"]),

    # Chapter 5: Singular orbit elimination
    ("prop:sing-direct", "proposition", "Direct exclusion of six singular orbits", 5,
     r"The six singular weight-$3$ support orbits with $|T|\ge 3$, $T=\{0,3\}$, $T=\{0,2\}$, "
     r"and $T=\{0,1\}$ (plus $G\equiv 0$ and $W_3=W_2=0$) are eliminated directly by "
     r"combinations of Methods E, R, B, and L.",
     [],
     ["thm:method-e1", "thm:method-e2", "thm:method-r", "thm:method-b", "thm:method-l"]),

    ("thm:branch2-flevel", "theorem", "Vanishing layer (F≡0) stratum exclusion", 5,
     r"No $\mathrm{EC}_5$ polynomial satisfies $F\equiv 0$ (the Hamming-layer profile vanishes "
     r"identically). Every order configuration under corner reversal and common inversion is "
     r"eliminated by high-order Taylor analysis and dead-slot propagation (Method E1).",
     [],
     ["thm:method-e1", "def:branching"]),

    ("thm:sing12", "theorem", "Singular orbit {1,2} exclusion", 5,
     r"No $\mathrm{EC}_5$ polynomial has singular weight-$3$ gradient support $T=\{1,2\}$. "
     r"The orbit is eliminated by the indeterminacy bootstrap combined with adjacent-swap "
     r"link criteria and regularity cascade analysis.",
     [("IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly12Sing.not_isBHCCPoly_of_open_cells12_sing12",
       "IntegrableSystems/BHCC/GlobalO1/O1OpenAssembly12Sing.lean")
      if Path("/home/kejace/devel/ddg-exports/c5-nonexistence/IntegrableSystems/BHCC/GlobalO1/O1OpenAssembly12Sing.lean").exists() else None],
     ["thm:method-e2", "thm:method-b", "cert:sing01-cell"]),

    ("thm:sing0", "theorem", "Singular orbit {0} exclusion", 5,
     r"No $\mathrm{EC}_5$ polynomial has singular weight-$3$ gradient support $T=\{0\}$. "
     r"This is the deepest case, requiring both the N01 non-vanishing theorem and "
     r"the universal 14-column off-core closure.",
     [],
     ["cert:sing0-n01", "cert:sing0-offcore", "thm:method-e2"]),

    ("thm:sing1", "theorem", "Singular orbit {1} exclusion via dead-slot propagation", 5,
     r"No $\mathrm{EC}_5$ polynomial has singular weight-$3$ gradient support $T=\{1\}$. "
     r"Dead-slot propagation (Method E1) on the collapse locus $S_1$ forces all eight slots "
     r"to vanish simultaneously, contradicting full support.",
     [],
     ["thm:method-e1", "prop:sing-direct"]),

    ("thm:singw3z", "theorem", "W3=0 stratum with nonzero W2 exclusion", 5,
     r"No $\mathrm{EC}_5$ polynomial lies in the World~II stratum $W_3=0$ with nonzero "
     r"weight-$2$ Wronskian $W_2$. The elimination combines multiaffine layer-degree exhaustion "
     r"(Method L) with indeterminacy bootstraps (Method B).",
     [],
     ["thm:method-l", "thm:method-b", "def:sing-dpv"]),

    # Certificate nodes (Chapter 5)
    ("cert:diag-corner", "theorem", "Branch I diagonal corner exclusion (GlobalO1DiagCorner)", 5,
     r"The diagonal corner $r=(1,1,1,1)$ of the Segre gradient in Branch~I ($\Delta\ne 0$) "
     r"is excluded by the \texttt{GlobalO1DiagCorner} certificate families, which verify "
     r"that any $\mathrm{EC}_5$ candidate with projective $3$-torus diagonal Segre gradient "
     r"violates E1-edge.",
     [("IntegrableSystems.BHCC.GlobalO1Branch1.Branch1Main.not_isBHCCPoly_of_allDegDisc_ne_zero_of_diagCorner",
       "IntegrableSystems/BHCC/GlobalO1Branch1/Branch1Main.lean")],
     ["thm:method-r", "thm:constbg"]),

    ("cert:level-ideal", "theorem", "Level-ideal branch exclusion (GlobalO1LevelIdeal)", 5,
     r"Branch~I configurations where the level polynomial ideal has a specific structure "
     r"are excluded by the \texttt{GlobalO1LevelIdeal} module, applying regularity cascades "
     r"with hyperplane rational rigidity (Method R) across all degrees $d\le 16$.",
     [],
     ["thm:method-r", "thm:branch1"]),

    ("cert:level-inf", "theorem", "Level-infinity exclusion (GlobalO1LevelInf)", 5,
     r"Branch~I level-infinity configurations are excluded by the \texttt{GlobalO1LevelInf} "
     r"module via E1-edge detection: edge section minors vanish, implying a potential reduction "
     r"and contradicting E1-edge.",
     [("IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfE1.not_isBHCCPoly_of_edgeSectionMinorsZero",
       "IntegrableSystems/BHCC/GlobalO1LevelInf/LevelInfE1.lean")],
     ["def:bhcc", "thm:branch1"]),

    ("cert:branch2-w2-sing", "theorem", "Branch II World II singular-cell exclusion (GlobalO1Branch2W2)", 5,
     r"All World~II configurations in Branch~II are reduced to the finite singular stratum "
     r"or excluded directly. The \texttt{GlobalO1Branch2W2} module handles the final open cell "
     r"\texttt{O1SingCell0}, combining Theorem~N01 and the universal $14$-column closure.",
     [("IntegrableSystems.BHCC.GlobalO1Branch2.Branch2Main.allDegDisc_ne_zero_of_isBHCCPoly_of_worlds",
       "IntegrableSystems/BHCC/GlobalO1Branch2/Branch2Main.lean")],
     ["thm:world1", "def:branching", "def:sing-dpv"]),

    ("cert:sing01-cell", "theorem", "Singular-cell-01 assembly (O1SingCell01)", 5,
     r"The singular cell assembly for orbits $\{0\}$ and $\{1\}$ is complete: "
     r"\texttt{O1OpenAssembly01Sing} proves $\lnot\,\mathrm{IsBHCCPoly}$ for any "
     r"$\mathrm{EC}_5$ candidate in this residual stratum.",
     [("IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly01Sing.not_isBHCCPoly_of_open_cells12_sing01_residual",
       "IntegrableSystems/BHCC/GlobalO1/O1OpenAssembly01Sing.lean")],
     ["thm:sing0", "thm:sing1", "thm:method-e2"]),

    ("cert:sing02-cell", "theorem", "Singular-cell-02 assembly (O1SingCell02)", 5,
     r"The singular cell assembly for orbit $\{0,2\}$ and related strata is complete: "
     r"\texttt{O1OpenAssembly02SingF1} proves $\lnot\,\mathrm{IsBHCCPoly}$ using "
     r"the Z1 equivalence between the F1 and Z1 residual conditions.",
     [("IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly02SingF1.not_isBHCCPoly_of_open_cells12_sing02Z1",
       "IntegrableSystems/BHCC/GlobalO1/O1OpenAssembly02SingF1.lean")],
     ["thm:method-b", "prop:sing-direct"]),

    ("cert:sing0-n01", "theorem", "Sing{0} N01 non-vanishing theorem", 5,
     r"In the finite singular stratum with support $T=\{0\}$, the auxiliary polynomial $N_{01}$ "
     r"does not vanish generically. This non-vanishing is a key prerequisite for the "
     r"off-core 14-column universal closure.",
     [],
     ["def:sing-dpv", "thm:method-b"]),

    ("cert:sing0-offcore", "theorem", "Sing{0} off-core 14-column universal closure", 5,
     r"All 14 columns of the off-core singular stratum with $T=\{0\}$ are universally "
     r"excluded by combining the N01 non-vanishing with dead-slot propagation "
     r"and indeterminacy bootstrap (Method B). This closure is unconditional over "
     r"any algebraically closed field of characteristic zero.",
     [],
     ["cert:sing0-n01", "thm:method-e1", "thm:method-b"]),

    # Chapter 6: Named families and published candidates
    ("thm:named-families", "theorem", "Named family exclusions (affine, facet products, symmetric quadrics)", 6,
     r"Over any algebraically closed field of characteristic zero, every named family "
     r"of four-cube equations is excluded from $\mathrm{EC}_5$: affine equations fail E3-core, "
     r"facet products $F(u|_{x_4=0})\cdot G(u|_{x_4=1})$ fail irreducibility, "
     r"symmetric quadrics fail five-cube consistency, and locally admissible examples fail E1-edge.",
     [("IntegrableSystems.BHCC.AffineExclusion.not_isBHCCPoly_affinePoly4",
       "IntegrableSystems/BHCC/AffineExclusion.lean")],
     ["thm:no-affine", "def:bhcc"]),

    ("thm:published-candidates", "theorem", "Published four-dimensional candidates excluded from ECfive", 6,
     r"All published four-dimensional candidate equations are excluded from $\mathrm{EC}_5$: "
     r"the eight-point $M_1'$ equation (Wang--Zhang--Maruno) uses only $8$ of $16$ vertices; "
     r"King--Schief and dual AKP stencils have $14$ points and admit no injective unit-cube placement; "
     r"the discrete DKP pair has $8$ vertices each; the Hirota four-simplex map is a map, not scalar.",
     [],
     ["def:bhcc", "def:equation"]),

    # Chapter 7: Global assembly
    ("thm:global-master", "theorem", "Global master reduction assembles all branch exclusions", 7,
     r"The global master reduction combines the exclusions of all branches "
     r"(constant background, Branch~I, Branch~II vanishing layer, World~I, "
     r"all singular orbits) to prove that no $\mathrm{EC}_5$ polynomial exists.",
     [("IntegrableSystems.BHCC.GlobalO1.global_o1_master_reduction",
        "IntegrableSystems/BHCC/GlobalO1/GlobalMain.lean"),
      ("IntegrableSystems.BHCC.GlobalO1.ConstBgComplete.global_o1_unconditional_reduction",
        "IntegrableSystems/BHCC/GlobalO1/ConstBgComplete.lean")],
     ["thm:constbg", "thm:branch1", "thm:dpv-duality", "thm:world1", "thm:branch2-flevel",
      "cert:branch2-w2-sing", "cert:sing01-cell", "cert:sing02-cell",
      "prop:sing-direct", "thm:singw3z", "thm:sing12"]),
]

# Filter out None leans
def clean_leans(lean_list):
    return [(n, f) for item in lean_list for n, f in [item] if item is not None]

# ---------------------------------------------------------------------------
# Build ID and label maps
# ---------------------------------------------------------------------------
label_to_node = {n[0]: n for n in NODES}
id_map = {n[0]: nid(n[0]) for n in NODES}

def chapter_name(idx):
    return CHAPTERS[idx]

def build_lean_items(lean_list):
    result = []
    for item in lean_list:
        if item is None:
            continue
        name, fpath = item
        result.append({
            "name": name,
            "status": "lean_ok",
            "file": fpath,
            "code": ""
        })
    return result

def build_deps(dep_labels):
    deps = []
    for lbl in dep_labels:
        if lbl not in id_map:
            continue
        node = label_to_node[lbl]
        deps.append({
            "id": id_map[lbl],
            "title": node[2],
            "label": lbl,
            "type": "uses"
        })
    return deps

def build_entry(node, include_body=True):
    label, kind, title, ch_idx, body, leans, dep_labels = node
    entry = {
        "id": id_map[label],
        "label": label,
        "title": title,
        "chapter": chapter_name(ch_idx),
        "kind": kind,
        "level": "medium",
        "ref": None,
        "sketch": False,
        "lean_status": "lean_ok" if leans else "empty",
        "mathlib_name": None,
        "status": None,
        "tags": None,
        "lean": build_lean_items(leans),
        "deps": build_deps(dep_labels),
        "reviewed": False,
        "maths_verdict": None,
        "lean_verdict": None,
        "reviews": [],
        "comments": []
    }
    if include_body:
        entry["body"] = body
    return entry

# ---------------------------------------------------------------------------
# Generate DOT and SVG
# ---------------------------------------------------------------------------
def build_dot():
    lines = ['digraph blueprint {', '  rankdir=TB;',
             '  node [shape=box, fontsize=9, margin="0.1,0.05"];',
             '  edge [arrowsize=0.5];']
    for node in NODES:
        label = node[0]
        title = node[2][:40] + ("..." if len(node[2]) > 40 else "")
        kind = node[1]
        color = {
            "theorem": "#ddeeff", "proposition": "#e8f4e8", "definition": "#fff4dd",
            "problem": "#ffeedd", "lemma": "#ede0ff",
        }.get(kind, "#f0f0f0")
        lines.append(f'  "{label}" [label="{label}\\n{title}", style=filled, fillcolor="{color}"];')
    for node in NODES:
        label = node[0]
        for dep in node[6]:
            if dep in id_map:
                lines.append(f'  "{dep}" -> "{label}";')
    lines.append('}')
    return '\n'.join(lines)

def gen_svg(dot_src):
    try:
        result = subprocess.run(
            ['/usr/bin/dot', '-Tsvg'],
            input=dot_src.encode(), capture_output=True, timeout=30
        )
        if result.returncode == 0:
            svg = result.stdout.decode('utf-8', errors='replace')
            # strip XML declaration
            if svg.startswith('<?xml'):
                svg = svg[svg.index('<svg'):]
            return svg
        else:
            print(f"dot failed: {result.stderr.decode()}", file=sys.stderr)
    except Exception as e:
        print(f"dot error: {e}", file=sys.stderr)
    return '<svg xmlns="http://www.w3.org/2000/svg" width="100" height="100"></svg>'

# ---------------------------------------------------------------------------
# Build refs dict for project.json
# ---------------------------------------------------------------------------
def build_refs():
    refs = {}
    for ch_idx, ch_name in enumerate(CHAPTERS):
        key = f"sec:{ch_name.lower().replace(' ', '-').replace(',', '')}"
        refs[key] = {"num": str(ch_idx + 1), "id": None, "abbr": "Chapter",
                     "kind": "chap", "ch": ch_idx, "anchor": ""}
    return refs

def build_loc():
    loc = {}
    for node in NODES:
        loc[id_map[node[0]]] = node[3]
    return loc

# ---------------------------------------------------------------------------
# Build chapters structure
# ---------------------------------------------------------------------------
def build_chapters():
    chapters = []
    for ch_idx, ch_name in enumerate(CHAPTERS):
        blocks = []
        nodes_in_ch = [n for n in NODES if n[3] == ch_idx]
        for node in nodes_in_ch:
            label, kind, title, _, body, leans, dep_labels = node
            block = {
                "t": "stmt",
                "label": label,
                "labels": [label],
                "title": title,
                "content_type": kind,
                "lean": [item[0] for item in leans if item is not None],
                "uses": dep_labels,
                "num": f"{ch_idx + 1}.{nodes_in_ch.index(node) + 1}",
                "id": id_map[label]
            }
            blocks.append(block)
        chapters.append({"title": ch_name, "labels": [], "num": str(ch_idx + 1), "blocks": blocks})
    return chapters

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    BP.mkdir(parents=True, exist_ok=True)
    C5.mkdir(parents=True, exist_ok=True)
    (C5 / 'chapters').mkdir(exist_ok=True)

    all_entries_with_body = [build_entry(n, include_body=True) for n in NODES]
    all_entries_no_body   = [build_entry(n, include_body=False) for n in NODES]

    chapters = build_chapters()

    # project.json
    project = {
        "title": "C5 nonexistence",
        "mode": "doc",
        "refs": build_refs(),
        "loc": build_loc(),
        "bib": [],
        "docTitle": "C5 nonexistence",
        "docAuthor": "Kristoffer Josefsson",
        "macros": {
            "\\K": "\\mathbb{K}",
            "\\ECfive": "\\mathrm{EC}_5",
            "\\REV": "\\operatorname{REV}",
            "\\INV": "\\operatorname{INV}",
            "\\supp": "\\operatorname{supp}",
        },
        "repo": "https://github.com/kejace/c5-nonexistence",
        "theme": THEME,
        "customTabs": [],
        "entries": all_entries_with_body,
        "chapters": chapters,
        "lazy": False,
        "proof_sources": []
    }
    (C5 / 'project.json').write_text(json.dumps(project), encoding='utf-8')

    # data.json (same as project.json for static export)
    (C5 / 'data.json').write_text(json.dumps(project), encoding='utf-8')

    # graph.json
    dot_src = build_dot()
    svg = gen_svg(dot_src)
    graph = {
        "entries": all_entries_no_body,
        "gvsvg": {"overview": svg}
    }
    (C5 / 'graph.json').write_text(json.dumps(graph), encoding='utf-8')

    # chapters/N.json
    for ch_idx, ch in enumerate(chapters):
        (C5 / 'chapters' / f'{ch_idx}.json').write_text(json.dumps(ch), encoding='utf-8')

    # extrefs.json
    (C5 / 'extrefs.json').write_text('{}', encoding='utf-8')

    # coverage.json
    roots = {}
    main_node = [n for n in NODES if n[0] == 'thm:main-o1'][0]
    for item in main_node[5]:
        if item:
            roots[item[0]] = [n[0] for n in NODES]
    coverage = {
        "kind": "c5",
        "roots": roots,
        "required_nodes": [n[0] for n in NODES],
        "source_hashes": {},
        "kernel": None
    }
    (C5 / 'coverage.json').write_text(json.dumps(coverage), encoding='utf-8')

    # proof-provenance.json
    (C5 / 'proof-provenance.json').write_text('[]', encoding='utf-8')

    # current-proof-provenance.json
    cpp = {
        "recorded_at": "2026-12-10T00:00:00+00:00",
        "revision": "main",
        "base_commit": "",
        "scope": [],
        "files": {}
    }
    (C5 / 'current-proof-provenance.json').write_text(json.dumps(cpp), encoding='utf-8')

    # proof-source-resolutions.json
    (C5 / 'proof-source-resolutions.json').write_text('{}', encoding='utf-8')

    # figures.json
    (BP / 'figures.json').write_text('{}', encoding='utf-8')

    # Compute stats
    n_total = len(NODES)
    n_done = sum(1 for n in NODES if n[5])  # has lean
    n_todo = n_total - n_done

    # __HGRAPH_DATA__
    hgraph_data = {
        "title": "C5 Nonexistence · Blueprint",
        "subtitle": "Four-dimensional scalar lattice equations consistent around the five-cube",
        "brand": None,
        "overviewHtml": None,
        "tabs": [],
        "footer": None,
        "sections": [{
            "category": None,
            "subtitle": None,
            "theme": THEME,
            "projects": [{
                "name": "C5 nonexistence",
                "root": "c5",
                "category": None,
                "author": None,
                "bookTitle": None,
                "tag": None,
                "links": None,
                "icon": None,
                "image": None,
                "imageAlt": None,
                "imageOffset": None,
                "imageFit": "contain",
                "blurb": None,
                "theme": THEME,
                "stats": {
                    "statements": n_total,
                    "done": n_done,
                    "partial": 0,
                    "todo": n_todo,
                    "pct": round(n_done / n_total * 100) if n_total else 0
                }
            }]
        }]
    }

    hgraph_json = json.dumps(hgraph_data, ensure_ascii=False)

    # index.html — mirrors cd4vt exactly, using /web/ prefix so build-site rewrites it
    index_html = f"""<!doctype html>
<html lang="en">
  <head>
    <meta charset="UTF-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1.0" />
    <title>C5 Nonexistence · Blueprint</title>
    <script>window.__HGRAPH_DATA__={hgraph_json}</script>
    <!-- __HGRAPH_DATA__: a static export (hgraph site) injects
         <script>window.__HGRAPH_DATA__={{...}}</script> here; `hgraph serve`
         leaves it empty and the app fetches /api/site instead. -->
    <script type="module" crossorigin src="./assets/index-C4TMhbz3.js"></script>
    <link rel="stylesheet" crossorigin href="./assets/index-BXW1kTPG.css">
  <link rel="stylesheet" href="./reader.css"><script type="module" src="./reader-bridge.js"></script><link rel="stylesheet" href="./reader-current.css"><link rel="stylesheet" href="./oldschool.css"><script type="module" src="./reader-current.js"></script></head>
  <body><header class="blueprint-site-nav"><a class="blueprint-site-brand" href="/web/"><span aria-hidden="true">◇</span> Four-dimensional scalar lattice equations consistent around the five-cube</a><nav aria-label="Main"><a href="/web/">Home</a><a href="/web/blueprint/#/c5" aria-current="page">Blueprint</a><a href="/paper/o1-bhcc.pdf">Paper</a><a href="https://github.com/kejace/c5-nonexistence">GitHub</a></nav></header>
    <div id="root"></div>
  </body>
</html>
"""
    (BP / 'index.html').write_text(index_html, encoding='utf-8')

    print(f"Blueprint generated: {n_total} nodes ({n_done} with Lean), {len(chapters)} chapters")
    print(f"Output: {BP}")

if __name__ == '__main__':
    main()
