# Constraints on a Ramsey core at order 62 in Erdős 151

Suppose $H(62)=13$ and a $K_4$-free graph on 62 vertices has no free set of size 13. Choose such a graph $G$ with the fewest edges. A set is free when it contains neither a triangle nor an edge that lies in no triangle of $G$. Call these latter edges bare.

Every edge-minimal triangle-Ramsey subgraph $C$, with isolated vertices discarded, then has the following necessary properties, using the prior written estimates cited below.

- $C$ has 21–24 vertices. Exactly two vertices have degree nine in $C$ and all its other vertices have degree eight.
- The two degree-nine vertices are nonadjacent in $C$. At least one degree-eight vertex has at most eleven edges in its core link.
- At core orders 21, 22, 23, and 24, respectively, the sum of the ambient degree deficits $12-\deg_G(v)$ over core vertices is at most 2, 1, 1, and 0.
- At order 24 both degree-nine links have fourteen edges. Exactly one degree-eight link has eleven edges and all the other degree-eight links have twelve.

A triangle-Ramsey graph forces a monochromatic triangle under every two-coloring of its edges. The existence of a core in $G$ follows by taking the red edges together with all bare edges if a triangle-free two-coloring of the edges were available. This would give a triangle-free spanning graph whose independent 13-sets are free in $G$.

This note records a structural restriction that builds on [Exten298's 31-vertex bound](https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7248078510). Exten298 has since posted a [written proof of the full 62-vertex case](https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7248593190). Lean checks the target-set path bound in Section 1. Sections 2–5 give the written counting argument, with an exact integer certificate for the finite inequalities in Section 4.

## 1. A target-set bound for paths of two bare edges

Let $P$ be the set of vertices of degree twelve at which every edge is bare, and put $p=|P|$. The previous argument guarantees $p\ge1$. For each $y\in P$, the full open neighborhood $S_y$ is independent and has twelve vertices. Write $N_b$ for the bare-edge neighborhood.

Fix any target set $Z$ and a vertex $y\in P$, and put $X=Z\setminus(S_y\cup\{y\})$. Every $x\in X$ has at least one bare neighbor in $S_y$. In its absence $S_y\cup\{x\}$ would be free. Two distinct outsiders with the same unique bare neighbor $s$ in $S_y$ are nonadjacent, as they share the bare-edge endpoint $s$. Both could replace $s$, making a free 13-set. Thus at most one such outsider uses each $s$. Charge each outsider of bare degree one into $S_y$ one additional unit at its sole neighbor. Only $s$'s seeing $X$ can receive that unit. Consequently
$$
2|X|\le \sum_{s\in S_y} \bigl(|N_b(s)\cap X|+{\bf 1}_{N_b(s)\cap X\ne\varnothing}\bigr).
$$
The key restriction is that an intermediate vertex with no bare edge to the chosen target outsiders contributes zero.

Fix now $Z$ as any union of the three classes $V(C),P,U=V(G)\setminus(V(C)\cup P)$. Let $\epsilon={\bf 1}_{P\subseteq Z}$, $a(x)=|N_b(x)\cap P|$, and $z(x)=|N_b(x)\cap Z|-\epsilon$. For each $y\in P$ and $x\in S_y$, the targets adjacent by a bare edge to $x$ lie outside $S_y$ by independence. The only excluded target is $y$ itself when $\epsilon=1$. Summing the last inequality and reversing the two summations gives
$$
\sum_x a(x)\bigl(z(x)+{\bf 1}_{z(x)>0}+2{\bf 1}_{x\in Z}\bigr)
\ge 2p(|Z|-\epsilon).
\tag{P}
$$
The term $2a(x){\bf 1}_{x\in Z}$ accounts for the targets in $S_y$ which were excluded on the left. The product when $a(x)=0$ vanishes even if $z(x)=-1$. We use all seven nonempty unions of the three classes.

The local bound and the summed bound before moving the excluded targets across the inequality are checked in [PrivatePaths.lean](PrivatePaths.lean). They adapt the earlier independent-neighborhood exchange from Exten298's minimum-host file.

## 2. Inputs and exchange budgets

Write $m=|V(C)|$, $d(x)=\deg_G(x)$, $\delta(x)=12-d(x)$, $j(x)$ for the number of incident nonbare edges, and $c(x)=\deg_C(x)$ at core vertices. Use $A=\{x\in V(C):d(x)\ge10\}$, $L=V(C)\setminus A$, and $\ell=|L|$.

Every ambient degree is at most twelve, because every neighborhood is free. The prior minimum-host incidence argument gives $j(x)=0$ or $j(x)\ge5$. Write $b(x)=|N_b(x)\cap V(C)|$, and let $q(x)$ count the edges from $A$ to $x$ outside $E(C)$. Assign witnesses for dirty core adjacencies as in CoreOrder.md, with $W_x$ the list assigned to $x$. In particular each witnessed center has a unique neighbor in $N_G(x)$, its pivot, and the edge to the pivot is nonbare at the center. The edge from $x$ to the pivot is bare. The quantity to be bounded is
$$
E=\sum_x E_x,\qquad E_x=|W_x|-q(x)(2\delta(x)+j(x)-2).
$$
The earlier argument gives
$$
E_x\le \begin{cases}
2q(x)& x\in P,\\
-(j(x)-2)q(x)&j(x)>0,\ \delta(x)=0,\\
-(\delta(x)+j(x)-3)q(x)&j(x)>0,\ \delta(x)\ge1.
\end{cases}
$$
Indeed a full-degree vertex has no witnesses, and otherwise there are at most $\delta(x)+1$ witnesses per pivot. At a pure vertex of positive deficit, the same earlier exchange shows $|W_x|\le2$ when $\delta=1$. For higher deficits, every independent subset of $W_x$ adjoins $N_G(x)$, so $\alpha(G[W_x])\le\delta(x)$. At $\delta=2,3,4$ the Ramsey bounds give $|W_x|\le8,17,31$, respectively. We use the smaller of the corresponding bound and $(\delta+1)q$. For other positive deficits the trivial bound 62 suffices.

For a pure vertex of ambient degree $12,11,10,9$, the previous bare-incidence calculation bounds its number of core neighbors by $5,6,6,8$, respectively. This count may include low core vertices because every core vertex has at least eight nonbare edges. For degree $d=11,10,9$, let $t=12-d$, and let $u\le3,8,17$, respectively, count outsiders with no bare neighbor in the neighborhood. Each pivot has at most $t+1$ private outsiders. Thus at least $2(61-d)-2u-d(t+1)$ bare incidences from the neighborhood to outsiders other than the center are required, with capacity at most $11d-8b$.

We refine the degree-eleven case when $b=6$. Let $S=N_G(x)$, and let $Y$ be the outsiders other than $x$ with no bare neighbor in $S$. Here $|Y|\le3$, and the previous inequality bounds the incidence total below by $78-2|Y|$ and above by 73. Hence $|Y|=3$, and the combined loss in the eleven anchor capacities from their respective maxima $4$ or $12$ is at most one. There is no low core anchor, and at least four of the five noncore anchors belong to $P$. The three vertices of $Y$ form a triangle, since a nonadjacent pair could join $S$. Each pair of this triangle must have a common neighbor in $S$ to prevent the pair from joining $S$, and the three common neighbors are distinct by $K_4$-freeness. So all three outsiders have at least two neighbors in $S$. A witnessed center belongs to $Y$ and has only one neighbor in $S$, which forces $W_x=\varnothing$ in this case.

Put $K=\sum_{v\in V(C)}(c(v)-8)$ and $D=\sum_{v\in A}\delta(v)$. The earlier lower bound of Bikov and Nenov gives $m\ge21$. The prior upper bound is $m\le31$. The earlier exclusion of an eight-regular core and the degree sum give $K\ge2$ even. All core degrees are in $\{8,9,10\}$, and every core vertex has a bare incident edge. A low vertex has $c=8,d=9,j=8$ and a unique bare neighbor.

For $\ell=0$, the pooled inequality in CoreOrder31.md gives
$$
E\ge 4m+12D+18K.
\tag{E0}
$$
For $\ell>0$, we retain the ambient degree term in the same pooled inequality. In its notation $r,g,h$ are the number of low neighbors of an active vertex, their sum of core-link degrees, and their internal edge count. The estimate gives
$$
E\ge\sum_{v\in A}
\bigg(4+9(c-8)+8r-g-2h+2\delta(v)(c-r-2)
    +\sum_{s\in N_C(v)}(c(s)-8)\bigg).
$$
At $c=8$, $r\le3$, with $\delta\ge1$ if $r=3$. If $r\le2$, then $8r-g-2h\ge3r$ and $2\delta(c-r-2)\ge8\delta$. If $r=3$, $g\le12$ and $h\le2$, so their sum with $2\delta(c-r-2)$ is at least $8+6\delta\ge3r+5\delta$. At $c=9$ the crossing term is at least $3r$ by the earlier nine-vertex link estimate and $r\le2$. At $c=10$, $r=0$. In these latter two cases the degree term is also at least $5\delta$. Every low vertex has at least three active core neighbors. Each surplus unit in the double sum is counted at least seven times, or at least eight if $\ell=1$, since a degree-nine vertex has at most two low neighbors and a degree-ten vertex has none. This gives
$$
E\ge 4m+5\ell+5D+
\begin{cases}
17K&\ell=1,\\
16K&\ell>1.
\end{cases}
\tag{E1}
$$

In both cases $E\le 2\sum_{x\in P}q(x)+2(62-m-p)\le124-2m+8p$, using the prior endpoint bounds. This forces $8p\ge6m-88$ when $\ell=0$, and $8p\ge6m+5\ell-92$ when $\ell>0$. The latter entails $p\ge5$.

## 3. The low-vertex cases

A core vertex with just one bare neighbor $b_0$ forces $b_0$ to see every member of $P$ other than itself by a bare edge. This follows by using the neighborhood $S_y$ at each $y\in P$. If $y\ne b_0$, the core vertex lies outside $S_y$ and needs a bare neighbor in $S_y$. As a result every core vertex has at least two bare edges for $p\ge13$. In any low case $p\le12$.

Use the description above for the unique bare neighbor of a low vertex. It cannot be in the core because seeing $P$ and the low vertex would give at least six bare incident edges. Two low vertices cannot have the same unique bare neighbor, as they would give two private outsiders at that neighbor in $S_y$ for any $y\in P$ seeing it.

There are two possibilities.

1. All the unique neighbors are outside $P$. Each has at least $p+1$ bare edges to $P$ and its low vertex. Therefore $p\le10$, since twelve bare edges would put it in $P$. All vertices of $P$ are independent since they share a bare neighbor. Each distinguished outside vertex sees all $p$ members of $P$ and exactly one low vertex.
2. A unique neighbor belongs to $P$. It sees all the other members of $P$, which are therefore independent. There is only one such center since $p\ge5$, and a different unique neighbor outside $P$ cannot see all of $P$ without making a triangle. There is exactly one low vertex. The center uses $p-1$ edges to $P$ and one to the low vertex, so its number of active neighbors is at most $12-p$.

When $P$ is independent, the vertices outside $P$ with $a(x)=0$ have no edges into $P$. There are at most $R(3,13-p)-1$ of them. In the star case use the $p-1$ leaves. The low vertex also has no edges to these leaves and is not counted among $a(x)=0$, giving the bound $R(3,14-p)-2$ for the latter count. Both bounds use the previous small free-set theorem for targets of size at most nine at order $R(3,t)$. The theorem follows from the good edge-coloring construction or the existence of a core with a neighborhood of size at least nine. Free sets on induced subgraphs remain free in $G$.

## 4. Exact arithmetic certificate

Each vertex contributes a column to the constraints. Its features are its class, $d,c,j,q,a,b$, whether it sees a low vertex by a bare edge, and the upper bound on $E_x$ from Section 2. The checker enumerates all integer possibilities allowed by the indicated degree bounds. At a core vertex the caps on $q$ and $a$ include $b\le q\le d-c-a$, since $a$ counts edges to noncore vertices and $q$ only counts extra edges within the core. A low vertex itself has $q=b=0$.

The ten equality rows count the host vertices, core vertices, low vertices, full pure vertices and star center, followed by
$$
\sum_x a(x)=12p,\qquad
\sum_{x\in V(C)} a(x)=\sum_{x\in P} b(x),\qquad
\sum_x q(x)=\sum_{x\in A}(d(x)-c(x)),\qquad
\sum_x b(x)=\sum_{x\in V(C)}(d(x)-j(x)).
$$
The last equality row counts the bare incidences into $L$, exactly $\ell$. The inequality rows impose (E0) or (E1), a lower bound on $K$, the zero-endpoint budget from Section 3 when applicable, the seven instances of (P), and a lower bound on $D$.

For each excluded case the certificate gives integer weights $w$, with nonnegative weights on inequality rows. Every allowable vertex column $v$ has $w\cdot v\le0$, and the case's right-hand side $r$ has $w\cdot r>0$. A graph would sum 62 allowable columns and would have a weighted sum at least $w\cdot r$, a contradiction. The verifier checks these inequalities directly with exact integers. It requires Python 3.10 or later and uses only the standard library.

    python3 check_certificate.py

The 580 cases include all low cases, all no-low cases with $m\ge25$ or $K\ge4$, and the excess ambient deficits at the four remaining orders. This leaves $K=2$. One degree-ten vertex is impossible, because its ambient deficit would be at most one and the earlier local exchange estimate gives $2e+70\le92+2\delta$ for its link size $e$. Thus $e\le12$, as also holds for every degree-eight link. Incidence rank gives at least as many core triangles as core edges, so the sum of link sizes is at least $12m+3$. This eliminates the single degree-ten case and leaves exactly two degree-nine vertices.

## 5. The degree-nine vertices and link deficits

Let $u,v$ be the two degree-nine vertices. Use $e_x$ for the number of core-link edges at $x$ and $\lambda=\sum_{c(x)=8}(12-e_x)$. Incidence rank implies
$$
e_u+e_v\ge27+\lambda.
\tag{R}
$$
The earlier eight-vertex link lemma identifies every degree-eight link with twelve edges as either cubic or the graph $Q$ specified in Appendix B. In $Q$ the two link-degree-two vertices have exactly the two link-degree-four vertices as neighbors. Each of those two distinguished pairs is nonadjacent. In particular neither perfect link type has adjacent vertices of link degree four. Call a core vertex exceptional if it is $u,v$ or has $c=8,e<12$. At a vertex with link $Q$, either both neighbors of codegree four are exceptional, or both neighbors of codegree two are exceptional. To see this, if a codegree-two edge joins two vertices with perfect links, both links are $Q$. Each common neighbor then sees both endpoints at codegree four, so its own link cannot be perfect.

**The two degree-nine vertices are nonadjacent.** If $uv$ is a core edge, adding the local exchange bounds at $u,v$ and keeping the term $2\delta+1$ from each endpoint in the other endpoint's neighborhood gives $2(e_u+e_v)\le56$. Hence $\lambda\le1$.

If $\lambda=0$, a $Q$ link is impossible because the only exceptional pair is adjacent. All edges except $uv$ then have codegree three. The sum of edge codegrees is divisible by three, and the codegree of $uv$ is between two and five. It must be three, which makes the sum of the nine link degrees at $u$ odd.

If $\lambda=1$, let $w$ be the unique degree-eight vertex with eleven link edges. If there are no $Q$ links, the net codegree deficit of two at $w$ forces both $wu,wv$ to have codegree two. All its other spokes have codegree three. Now $e_u+e_v=28$, forcing codegree five for $uv$. A triangle-free nine-vertex link with a degree-five vertex that cannot be made bipartite by deleting one edge must have at least two degree-two vertices. Indeed the three vertices outside the degree-five vertex's closed neighborhood must induce a path. At least two of the five neighbors must attach to the path's middle, or putting the middle on their side would give a partition with at most one internal edge. Each such neighbor has degree two. The link at $u$ has only one degree-two vertex $w$, a contradiction.

If $Q$ links occur, the nonadjacent exceptional pair used by any $Q$ vertex includes $w$ and one of $u,v$. Hence $w$ has at most one high neighbor. Call a $Q$ vertex type 2 if both codegree-two neighbors are exceptional, and type 4 otherwise. These types are exclusive, since there are only three exceptional vertices and the two pairs of marked neighbors are disjoint. A type 2 vertex $x$ has codegree two to $w$. In the link at $w$ its two neighbors are precisely the codegree-four neighbors of $x$. Such a neighbor is either the one high neighbor of $w$, if present, or another type 2 vertex. It cannot be cubic and cannot be type 4 because the latter would see the adjacent $x,w$ both at codegree four. If any type 2 vertex exists, the link at $w$ contains an isolated cycle or a cycle attached to the remainder at the one high neighbor. Each cycle has length at least four and its other vertices have degree two in the link. In the isolated case the remainder has at most four vertices. In the attached case an odd cycle leaves at most four vertices including the attachment, and an even cycle leaves at most five. In all cases the link can be made bipartite by deleting at most one edge, which is impossible for a minimal core. So there are only type 4 vertices. All their edges to $w$ have codegree four, and $w$ has at most one other edge to an exceptional vertex. Its remaining edges have codegree three. Its net codegree loss cannot be two. This excludes adjacency.

**There is a deficient degree-eight link.** Suppose now $u,v$ are nonadjacent and $\lambda=0$. Each $Q$ vertex has either both $u,v$ as codegree-two neighbors or both as codegree-four neighbors. A type 2 vertex has both its codegree-four neighbors of type 2, since a cubic neighbor cannot have a codegree-four spoke and a type 4 neighbor would see adjacent vertices of codegree four. In the link at $u$ these type 2 vertices would form isolated cycles, each of length at least four. The rest of the nine-vertex link then has at most five vertices, or at most four when the cycle is odd. This again allows a deletion of at most one edge to make the link bipartite. Thus all $Q$ vertices have type 4. The codegree-two edges on these vertices form a triangle-free 2-regular graph by the description of $Q$. The link degree sum at each of $u,v$ is $27+q_4$ where $q_4$ is the number of type 4 vertices. Parity makes $q_4$ odd. The 2-regular graph then forces $q_4\ge5$, so both high links have at least sixteen edges. The local exchange inequality gives $e_x\le14+\delta(x)$ at each high vertex, forcing $D\ge4$, contrary to Section 4.

When $m=24$, $D=0$ and the same local inequality gives $e_u,e_v\le14$. By (R) and $\lambda\ge1$, equality holds at both high vertices and $\lambda=1$.

## References and verification

- The previous order-62 arguments, small free-set bounds and link facts are in [Exten298's notes at PR #20460](https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7247406800).
- The minimum-host lemmas and the pooled inequality appear in [CoreOrder.md and MinimumHost62.lean](https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7247879810). The bound of 31 and the crossing-term refinement appear in [CoreOrder31.md](https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7248078510).
- The lower bound of 21 is Theorem 1.2 of [Bikov and Nenov](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf). See also [Bikov, Theorem 8.2](https://arxiv.org/abs/1604.03716) for the minimum core degree. Ramsey numbers are listed in [Radziszowski's survey](https://www.cs.rit.edu/~spr/ElJC/sur.pdf).
- The Lean check uses Lean 4.33.1 and the Mathlib version pinned by formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Run the following from that project and see [audit.txt](audit.txt) for the result.

    lake env lean /path/to/PrivatePaths.lean
