```python
from itertools import combinations
from collections import Counter
import sympy as s

# Simplify the two residual certificates: look for an entrywise-capped
# generalized inverse, so no orbit sums or face enumeration are needed.
# For normalized w with Aw >= (4/9)1, p=(9Aw-4*1)/5 is a probability
# vector. If A R A=A and R*1=1/5, then 81*T=40+25*p'Rp exactly.
# Hence max_ij R_ij <= 8/25 suffices by four-colorability.
Ss=[(-30,-29,-22,-11,1),(-26,-22,-21,-13,-11)]
Q=s.Rational
def h(a,b):
    return sum(1 if (i-j)%5 in (0,1,4) else -1
               for i in range(5) if a>>i&1 for j in range(5) if b>>j&1)
for S in Ss:
    A=s.zeros(10)
    for i in range(5):
        A[i,(i+1)%5]=A[(i+1)%5,i]=1
    for i,a in enumerate(S,5):
        for j in range(5):
            A[i,j]=A[j,i]=abs(a)>>j&1
    for (i,a),(j,b) in combinations(enumerate(S,5),2):
        z=(h(abs(a),abs(b))-s.sign(a*b)*s.sqrt(h(abs(a),abs(a))*h(abs(b),abs(b))))/2
        assert z in (0,1)
        A[i,j]=A[j,i]=z
    one=s.ones(10,1)
    K=s.Matrix.hstack(*A.nullspace())
    N=K*(K.T*K).inv()*K.T
    R=(A+N).inv()-N
    assert A*R*A==A and R*one==one/5 and R==R.T
    print("S",S,"pseudoinverse entries (value,count)",sorted(Counter(R).items()))
    # R+t*N is equally valid. Its entrywise maximum is convex piecewise
    # linear; test zero and every crossing of unequal slopes exactly.
    lines=set(zip(R,N))
    ts={s.S.Zero}|{(b-a)/(u-v) for (a,u),(b,v) in combinations(lines,2) if u!=v}
    best=min((max(a+t*b for a,b in lines),abs(t),t) for t in ts)
    for t in dict.fromkeys([s.S.Zero,best[2]]):
        U=R+t*N
        cap=max(U); bound=(40+25*cap)/81
        print("t",t,"largest entry",cap,"T upper",bound,"P upper",3*bound/4,
              "margin",Q(4,9)-3*bound/4)
    # Also verify the earlier stronger identity without basis coordinates:
    # some nonnegative B satisfies A*B*A=3J-A and A*B*1=5*1.
    import networkx as nx
    G=nx.from_numpy_array(__import__('numpy').array(A,dtype=int))
    aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    B=s.zeros(10)
    selected=([(0,2,1),(0,3,1),(0,5,Q(1,2)),(0,7,Q(1,2))]
              if S==Ss[0] else [(0,2,1)])
    edges=[]
    for i,j,c in selected:
        orb=sorted({tuple(sorted((f[i],f[j]))) for f in aut})
        for a,b in orb:
            B[a,b]=B[b,a]=Q(c,2)
        edges.append((c,orb))
    assert min(B)>=0 and A*B*A==3*one*one.T-A and A*B*one==5*one
    print("nonzero unordered products in 172-324*T=(18Aw-8)'B(18Aw-8):",edges)
```
