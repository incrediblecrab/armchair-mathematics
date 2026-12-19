```python
from math import isqrt
from collections import Counter
import networkx as nx
import numpy as np

# Eliminate the degree cutoff in the three-tip template. A copy of degree
# <=4 can be deleted without increasing R, retaining all original vertices
# and mandatory parent edges of the other copies. Thus every remaining
# copy has degree >=5. Write c_i for the number of copies at skeleton site i.
#
# Count twice the edge sum, by directed incidences. At site i, t is its
# original's mandatory original degree, m the largest skeleton degree in
# its closed neighborhood, s=|B_2(i)|-1. Every neighbor of a vertex at i
# has degree <= m+c_i+z, z=sum of copy counts over B_2(i) minus site i.
# Hence the site's contribution is >= (sqrt(t)+sqrt(5)*c_i)/sqrt(m+c_i+z).
#
# Rebalance that contribution by adding phi(c_j)-phi(c_i) for every
# distinct j within distance two. The transfers sum to zero. For
# phi(x)=p/100*(sqrt(h+x)-sqrt(h)), concavity and phi(0)=0 give
# sum_j phi(c_j)>=phi(z). This leaves only TWO integer variables,
# c_i and z, even with arbitrarily many copies and arbitrary added edges.

def local_types(a,full):
    H=nx.cycle_graph(6*a)
    tips=[]
    for i in (0,2*a,4*a):
        v=i
        for _ in range(a):
            w=len(H); H.add_edge(v,w); v=w
        tips.append(v)
    T=H.copy()
    if not full:
        T.remove_edge(3*a-1,3*a)
    return Counter((T.degree(i),max(H.degree(j) for j in [i,*H[i]]),
                    len(nx.single_source_shortest_path_length(H,i,cutoff=2))-1)
                   for i in H)

profiles={(a,f):local_types(a,f) for a in range(1,13) for f in (0,1)}
types=sorted(set().union(*profiles.values()))
print("site types (mandatory degree, max neighboring skeleton degree, other sites within 2)",types)
print("profiles a=4",profiles[4,0],profiles[4,1])

S=1<<22
Q=100*S
cap=256
Z=65536
# A wider z interval costs little precision: the reciprocal term takes
# its upper denominator endpoint and the increasing transfer its lower one.
ends=list(range(129))
while ends[-1]<Z:
    ends.append(min(Z,ends[-1]+max(1,ends[-1]//64)))
zl=np.array(ends[:-1],dtype=np.int64)
zu=np.array(ends[1:],dtype=np.int64)-1
cs=np.arange(cap,dtype=np.int64)[:,None]

def rt(q): return isqrt(q*S*S)
def scaled_ratio(t,den):
    return np.array([isqrt(t*S*S//i) for i in range(1,int(den.max())+1)],
                    dtype=np.int64)[den-1]
base={}
for t,m,s in types:
    den=m+cs+zu
    if (t,m) not in base:
        base[t,m]=100*(scaled_ratio(t,den)+cs*scaled_ratio(5,den))

def certify(p,h):
    # For c>=256, let y=sqrt(m+c+z). Then sqrt(h+z)>=y-sqrt(c+3).
    # AM-GM on sqrt(5)c/y+(p/100)y proves the balanced contribution >=
    # sqrt(c)*(2sqrt((p/100)sqrt(5))-(p/100)*
    # [sqrt(1+3/256)+6sqrt(1+h/256)]), dropping nonnegative constants.
    leading=isqrt((100*p*S*rt(5)))  # floor lower bound on Q*sqrt(p/100*sqrt(5))
    tail=16*(2*leading-p*((rt(cap+3)+16)//16+6*((rt(cap+h)+16)//16)))
    if tail<Q:
        return
    # c<256, z>=Z: the transfer alone already gives at least 1.
    if p*(rt(h+Z)-rt(h)-6*(rt(h+cap)+1-rt(h)))<Q:
        return
    phiz=p*np.array([rt(h+int(z))-rt(h) for z in zl],dtype=np.int64)
    phic=p*np.array([rt(h+int(c))+1-rt(h) for c in cs[:,0]],dtype=np.int64)[:,None]
    b={k:min(Q,int((base[k[:2]]+phiz-k[2]*phic).min())) for k in types}
    gaps={(a,f):sum(v*b[k] for k,v in C.items())-6*a*Q
          for (a,f),C in profiles.items()}
    # A new unit of a eventually contributes exactly 9 ordinary sites.
    inc=9*b[2,2,4]-6*Q
    return min(gaps.values()),inc,b,gaps

best=None
for h in (1,4,9,16):
    for p in (8,10,12,14,16):
        r=certify(p,h)
        if r:
            key=min(r[0],r[1])
            if best is None or key>best[0]:
                best=(key,p,h,r)
key,p,h,(small,inc,b,gaps)=best
print("best p,h",p,h,"denominator for bounds on 2R",Q)
print("certified site numerators",sorted(b.items()))
print("lower numerators for 2R-6a, [tree, full] by a",
      [(a,[gaps[a,f] for f in (0,1)]) for a in range(1,8)])
print("increment numerator",inc)
for a in range(4,12):
    for f in (0,1):
        assert profiles[a+1,f]==profiles[a,f]+Counter({(2,2,4):9})
print("positive all tested regimes?",min(small,inc)>0)
```
