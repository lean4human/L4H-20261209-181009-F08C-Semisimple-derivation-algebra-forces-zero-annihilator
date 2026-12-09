# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Semisimple derivation algebra forces zero annihilator

## Original statement

    Let $k$ be algebraically closed of characteristic $0$ and $A$ a finite-dimensional evolution algebra over $k$. Let $\mathrm{Ann}(A)=\{x\in A:xA=0\}$. If $\mathrm{Der}(A)$ is semisimple (its solvable radical is zero), then $\mathrm{Ann}(A)=0$. The case $A=0$ is allowed and trivially satisfies the conclusion.

## Source or original work

    Mathesis: kmvq31-sl3-obstruction, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23957572-a-negative-answer-to-question-31-section-2-2-5-page-24-arxiv-2610-22248v1/blob/e993242152508098716abeef73309dd57b8d22cc/versions/v2/manuscript/kmvq31-sl3-obstruction/note.tex
    Statement location: quote_1: bytes 4572..4617 sha256 0a7973bdb5b1b60a9ac1d0b11276f54e458a58bbcc79026b5e85412b4fa8fa27; quote_2: bytes 2726..2747 sha256 bc3133f4a043bd4dd0a75b9a9f98a113580e4e685118651f69ffa1efc740dc87
    Mathesis target: mathesis-papers/10.5281-zenodo.23957572-a-negative-answer-to-question-31-section-2-2-5-page-24-arxiv-2610-22248v1/direct-dc69380031db0ba070c0db61
    Source SHA-256: 32b17d67f68cc25b55ab129b75637678decc034672e3207fa43116db555706e1
    Target SHA-256: 4bc2162fe90c282205d2dcfd3806c3ab25d3d3d730f43bc7413329aeeda064c9
    Public package SHA-256: 22e94ccd731c8726211d33472aadb98850fede22f7675329c6d6489a98834f32

## Definitions and assumptions

    definitions: Evolution algebra and $\mathrm{Der}(A)$ as in c1. $\mathrm{Ann}(A)=\{x:xA=0\}$. Semisimple: solvable radical zero.
    
    domains: $k$ algebraically closed of characteristic zero; $A$ finite-dimensional evolution algebra over $k$ of dimension $d$.
    
    quantifiers: For all $k$, $d$, $A$: if $\mathrm{Der}(A)$ is semisimple then every $x$ with $xA=0$ is $0$.
    
    assumptions: $k$ algebraically closed of characteristic zero (standing assumption of §2); $A$ evolution; $\mathrm{Der}(A)$ semisimple.
    
    boundaries: $A=0$ (d = 0) is allowed; then $\mathrm{Der}(A)=0$ is semisimple and $\mathrm{Ann}(A)=0$ trivially.
    
    nonvacuity: $E(b)$ with $b$ the identity form of dimension $3$ has $\mathrm{Der}=\mathfrak{so}_3$ semisimple (Corollary cor:converse).
    
    prerequisites: Semisimple Lie algebras are perfect and have no nonzero solvable ideals; traces of representations of perfect Lie algebras vanish.
