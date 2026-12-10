# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Distance profiles giving resolving pairs in a theta-graph family

## Original statement

    Take the graph with the three internally disjoint paths $u,a,b,v$, $u,c,d,v$, and $y_0,y_1,\ldots,y_r$ with $y_0=u$ and $y_r=v$. Its edges are exactly the edges of these paths. Write $d_G(x,z)$ for the shortest-path distance and define the ordered profile of $x$ to be $(d_G(x,a),d_G(x,y_1))$. For each integer $r\ge6$, and also for $r=2,4$, this profile map is injective, so $\{a,y_1\}$ resolves the graph.
    
    For $r\ge6$, the profiles at $(u,v,a,b,c,d)$ in that order are $(1,1),(2,4),(0,2),(1,3),(2,2),(3,3)$. For each integer $1\le j\le r-1$, the profile at $y_j$ is $(\min(j+1,r-j+2),\min(j-1,r-j+4))$.
    
    For $r=2$, the profiles in order $(u,v,a,b,c,d,y_1)$ are $(1,1),(2,1),(0,2),(1,2),(2,2),(3,2),(2,0)$. For $r=4$, the profiles in order $(u,v,a,b,c,d,y_1,y_2,y_3)$ are $(1,1),(2,3),(0,2),(1,3),(2,2),(3,3),(2,0),(3,1),(3,2)$.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    The uniform formula assumes $r\ge6$. The two additional profiles use the fixed lengths $r=2$ and $r=4$.
