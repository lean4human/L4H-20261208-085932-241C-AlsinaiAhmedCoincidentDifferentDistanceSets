# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Graphs with Coincident Detour and Geodesic Different-Distance Sets (Alsinai–Ahmed, Problem 4.4)

## Original statement

    Let $G$ be a finite simple connected graph with vertex set $V(G)$ and order $n\ge 2$. Write $d_G(u,v)$ for the length in edges of a shortest $u$–$v$ path and $D_G(u,v)$ for the length in edges of a longest simple $u$–$v$ path, with $D_G(u,u)=0$. A nonempty proper subset $S$ of $V(G)$ is a detour different-distance set (DDD set) when $D_G(w,u)\ne D_G(w,v)$ for every $w\in V(G)\setminus S$ and all distinct $u,v\in S$. A geodesic different-distance set satisfies the same condition with $d_G$ in place of $D_G$.
    
    Characterize the graphs $G$ for which, for every nonempty proper subset $S\subsetneq V(G)$, $S$ is a DDD set if and only if $S$ is a geodesic different-distance set.
    
    Prove the following characterization. For each distance $\delta\in\{d_G,D_G\}$ and pair of distinct vertices $u,v$, start from $C_0^\delta(u,v)=\{u,v\}$. In each round retain the current vertices and simultaneously add every vertex $w$ for which $\delta(w,x)=\delta(w,y)$ for some distinct $x,y$ in the current set. Stop when the set is unchanged. It stabilizes within $n$ rounds, so write $C_n^\delta(u,v)$ for the resulting set.
    
    The two families coincide if and only if for every distinct $u,v$ and every vertex $w$, both of the following hold. If $d_G(w,u)=d_G(w,v)$, then $w\in C_n^{D_G}(u,v)$. If $D_G(w,u)=D_G(w,v)$, then $w\in C_n^{d_G}(u,v)$.
    
    Lemma 3.11 gives a sufficient condition. For each observer $w$, the two distances have the same equality classes on $V(G)\setminus\{w\}$.

## Source or original work

    Ammar Alsinai and Hanan Ahmed, Detour different-distance sets in graphs, arXiv:2611.26653v1, 17 November 2026. DOI 10.48550/arXiv.2611.26653. §4, Problem 4.4, second clause, p. 13. Definition 1.1 and the geodesic definition in §1, p. 1. See also Theorem 2.1, p. 3, and Lemma 3.11, p. 13.

## Definitions and assumptions

    $G$ is finite, simple and connected with $n\ge 2$. A different-distance set $S$ is nonempty and proper. The observer satisfies $w\notin S$, and the pair satisfies $u,v\in S$ and $u\ne v$.
