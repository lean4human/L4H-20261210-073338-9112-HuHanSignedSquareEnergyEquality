# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hu–Han Problem 6.1 on equality in signed square-energy bounds

## Original statement

    Classify, up to switching and isomorphism, the connected signed graphs $\Sigma=(G,\sigma)$ attaining either sharp bound
    
    $$n-1\le s^+(\Sigma)\le 2m-n+1.$$
    
    The Lean target states the two complete classifications.
    
    1. $s^+(\Sigma)=2m-n+1$ if and only if $G$ is a tree or $\Sigma$ is a balanced complete signed graph.
    2. $s^+(\Sigma)=n-1$ if and only if $G$ is a tree or $\Sigma$ is an antibalanced complete signed graph.

## Source or original work

    Fu-Tao Hu and Xiao Han, From the Square-Energy Conjecture to Signed Graphs: Sharp Bounds for Positive Square Energy, arXiv:2608.18492v1 (19 August 2026). Problem 6.1(i)–(ii), p. 12.

## Definitions and assumptions

    Let $G=(V,E)$ be any finite connected simple undirected graph with $n=|V|$ vertices and $m=|E|$ unordered edges. Let $\sigma:E\to\{+1,-1\}$ be any signing. The real symmetric signed adjacency matrix $A(\Sigma)$ has entry $\sigma(\{u,v\})$ at each adjacent pair $u,v$ and entry $0$ elsewhere. If $\lambda_1,\ldots,\lambda_n$ are its eigenvalues, counted with multiplicity, set $s^+(\Sigma)=\sum_{\lambda_i>0}\lambda_i^2$.
    
    A switch by $\theta:V\to\{+1,-1\}$ replaces each edge sign $\sigma(\{u,v\})$ by $\theta(u)\sigma(\{u,v\})\theta(v)$. A signing is balanced if it can be switched to the all-positive signing and antibalanced if it can be switched to the all-negative signing. The one-vertex graph is included. The Lean target labels the vertices by $\{0,\ldots,n-1\}$ and uses a Boolean function on unordered pairs, whose values enter the target only on edges.
