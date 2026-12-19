```python
from collections import Counter
from functools import lru_cache
from math import isqrt
from random import Random
import networkx as nx
import sympy as sp

# Quantify the residual case of the witness reduction: a nontrivial
# 2-connected block B with pendant arms of lengths 0,1,2, at most
# one of length 2. A lexicographically smallest counterexample has
# negative gain on EVERY core edge; peeling all tips has gain <1,
# since restoring them increases radius by at most one.
#
# T = tr(N^2) = sum_edges 2/(d_u d_v), N the normalized adjacency.
# Prove, without assuming any deletion signs,
# T < 8 sum_{e in B} (R(G)-R(G-e)) + (21/4)(R(G)-R(G-tips)).
K = sp.Rational(21,4)
beta = sp.sqrt(sp.Rational(3,2))
def positive(x):
    assert sp.simplify(x).is_positive is True, x
positive(8-K*beta)
positive(K-4-2/sp.sqrt(3))

# At core vertex u let d be its full degree, S the sum of weights of
# incident CORE edges, h=sqrt(d/(d-1))-1, c=1/2-(d-1)h.
# Its contribution to the sum of core-edge gains is c*S if unarmed,
# and c*S+h*S-(d-1)*h*w if armed, w its exterior edge weight.
# c = 1/[2(sqrt(d)+sqrt(d-1))^2] > 1/(8d).
# AM-GM gives T_core <= sum_u S/d. What remains to pay per arm is
# 8*((d-1)*h*w-h*S) plus the arm's contribution to T.
#
# Length 1: the tip costs at least w-beta*h*S when restored after
# peeling. In sequential deletion each neighboring core degree
# decreases by at most one, from at least 3, hence the factor beta.
# As (d-1)h<1/2 and 2w<=2/sqrt(3), K times this gain suffices.
#
# Length 2: w=1/sqrt(2d); the trace cost is 1+1/d. The exact tip
# gain is 1/sqrt(2)-(1-1/sqrt(2))/sqrt(d). Check d=3 exactly;
# for d>=4 bound the cost above and gain below at d=4.
def gain2(d):
    return 1/sp.sqrt(2)-(1-1/sp.sqrt(2))/sp.sqrt(d)
positive(K*gain2(3) -
         (8*(sp.sqrt(sp.Rational(3,2))-1)*2/sp.sqrt(6)+1+sp.Rational(1,3)))
positive(K*gain2(4)-(4/sp.sqrt(8)+1+sp.Rational(1,4)))

P = 1 << 100
@lru_cache(None)
def unit(q):
    return isqrt(P*P//q)

def types(G):
    return Counter(G.degree[u]*G.degree[v] for u,v in G.edges())

def edgegain(G,u,v):
    C=Counter({G.degree[u]*G.degree[v]:1})
    for x,y in ((u,v),(v,u)):
        d=G.degree[x]
        for z in G[x]:
            if z!=y:
                C[d*G.degree[z]]+=1
                C[(d-1)*G.degree[z]]-=1
    return C

def positive_radical(C,q=0):
    lo = P*q+sum(v*unit(i)+min(0,v) for i,v in C.items())
    if lo<=0:
        positive(q+sum(v/sp.sqrt(i) for i,v in C.items()))

rng=Random(68451)
audit=Counter()
for B in nx.graph_atlas_g():
    if len(B)<3 or not nx.is_biconnected(B):
        continue
    for repeat in range(3):
        G=B.copy()
        tips=[]
        n=len(B)
        for u in B:
            ell=rng.randrange(2)
            if repeat==2 and u==0:
                ell=2
            if ell:
                nx.add_path(G,[u]+list(range(n,n+ell)))
                n+=ell
                tips.append(n-1)
        C=types(G)
        T=sum(sp.Rational(2*v,i) for i,v in C.items())
        layer=C.copy()
        layer.subtract(types(G.subgraph(set(G)-set(tips))))
        gains=Counter()
        for u,v in B.edges():
            gains.update(edgegain(G,u,v))
        # Sum is 4 times the claimed strict slack; retain signed terms.
        slack=Counter({q:32*c for q,c in gains.items()})
        slack.update({q:21*c for q,c in layer.items()})
        positive_radical(slack,-4*T)
        audit["core/arm profiles"]+=1
        audit["core edge deletions"]+=B.number_of_edges()
print("Exact trace-versus-deletion audit:",dict(audit))

# Thus T<21/4 for a smallest counterexample. Combine this with a
# finite radius obstruction, using the normalized matrix only to
# infer a necessary integer inequality. For an h-ball centered at x,
# the norm of N^h e_x is >=sqrt(d_x/(2m)) by projection onto the unit
# Perron vector sqrt(d)/(sqrt(2m)). All walks of length h from x stay
# in the ball, so the principal submatrix there has spectral radius
# >=(d_x/(2m))^(1/(2h)), and trace of its square >=(1/(2m))^(1/h).
# On a length-r geodesic take centers spaced 2h+1 apart. Their balls
# are disjoint, and their square traces sum to at most T. Finally
# R>=m/sqrt(2m-n+1)>sqrt(m/2); hence 2m<4r^2 for a counterexample.
# We obtain  (floor(r/(2h+1))+1)^h < 4*r^2*(21/4)^h  for EVERY h.
#
# First certify an infinite tail, not merely a bounded numerical scan:
# p>r/(2h+1) implies r^(h-2)<4*(K*(2h+1))^h, monotone for h>2.
def tail(h):
    def impossible(r):
        return r**(h-2)*4**h >= 4*(21*(2*h+1))**h
    a,b=1,2
    while not impossible(b):
        a,b=b,2*b
    while b-a>1:
        m=(a+b)//2
        if impossible(m):
            b=m
        else:
            a=m
    return b
bound,hbest=min((tail(h),h) for h in range(3,60))
survive=[]
for r in range(1,bound):
    if all((4*(1+r//(2*h+1)))**h < 4*r*r*21**h
           for h in range(1,r//2+1)):
        survive.append(r)
rmax=max(survive)
# R>=sqrt(n-1) and R<r gives n<=r^2, strictly 2m<4r^2.
print("Uniform tail: all r >=",bound,"excluded by h =",hbest)
print("Largest r not excluded by exact disjoint-ball inequalities:",rmax,
      "; smallest-counterexample bounds n <=",rmax**2,"m <=",2*rmax**2-1)
print("These are finite-search bounds, NOT an exhaustive graph search.")
```
