```python
from itertools import product, combinations
from functools import cache
from collections import Counter, defaultdict
from math import comb, factorial
from fractions import Fraction
from time import monotonic

P = [p for p in product(range(4), repeat=4) if p[0]==0 and
     all(p[i]<=1+max(p[:i]) for i in range(1,4))]
p0 = (0,1,2,3)
z = lambda p: max(p)+1
up = {p:[q for q in P if all(p[i]!=p[j] or q[i]==q[j]
                              for i,j in combinations(range(4),2))] for p in P}
ax = [(0,1),(2,3),(0,2)]
sides = [(0,1),(1,2),(0,2)]
def forest(p,I):
    u=list(p)
    for i in I:
        a,b=(u[j] for j in ax[i])
        if a==b: return False
        u=[a if c==b else c for c in u]
    return True
rank = (0,1,1,1,1,2,2,2,2,3)
supp = ((),sides[0],sides[1],sides[2],sides[2],*sides,(0,1,2),(0,1,2))
delta = {(p,f):max(l for l in range(rank[f]+1) for I in combinations(supp[f],l)
                    if forest(p,I)) for p in P for f in range(10)}
def balanced(m,k):
    sizes = [1,m,m,k,m-k,1,1,1,3*m*m-2*m*k,1]
    J={0:{j:a for j,a in enumerate(sizes) if a},9:{9:1}}
    for f,side,lines in [(1,5,2*m-k),(2,6,2*m-k),(3,7,m),(4,7,2*m)]:
        if sizes[f]: J[f]={f:1,side:1,8:lines,9:1}
    for f in (5,6,7,8): J[f]={f:1,9:1}
    return J
def pencils(a,b):
    sizes=[1,a,b,0,0,int(a>=2),int(b>=2),0,a*b,int(a*b>0 and a+b>=3)]
    J={0:{j:c for j,c in enumerate(sizes) if c}}
    for f,side,other in [(1,5,b),(2,6,a)]:
        if sizes[f]:
            J[f]={j:c for j,c in [(f,1),(side,sizes[side]),(8,other),(9,sizes[9])] if c}
    for f in (5,6,8,9):
        if sizes[f]: J[f]={g:1 for g in (f,9) if sizes[g]}
    return J

@cache
def S(n,k):
    if k<0 or k>n: return 0
    return 1 if n==0 else k*S(n-1,k)+S(n-1,k-1)
@cache
def omega(clique,h,k,d):
    if clique:
        return S(h,k+d)*factorial(k+d)//factorial(k)
    return comb(h,k)*factorial(d)*S(h-k,d)

def pair(i,j): return (i,j) if i<j else (j,i)

# An old quotient is the partition of the marks and the simple graph E
# induced by the marked blocks. Unmarked blocks are mutually twin.
def graph(edges,neighbors):
    start=(p0,tuple(sorted(pair(*e) for e in edges)))
    todo=[start]; rules={}; covers={}
    while todo:
        t=todo.pop()
        if t in rules: continue
        p,E=t
        covers[t]=[q for q in up[p] if z(q)==z(p)-1 and any(
            q[p.index(i)]==q[p.index(j)] for i,j in E)]
        L=Counter()
        B={p[i] for i in neighbors}
        for q in up[p]:
            fn=[q[p.index(i)] for i in range(z(p))]
            qb=sorted({fn[i] for i in B})
            for d in range(len(qb)+1):
                for D in combinations(qb,d):
                    augmented=set(E)
                    for b in D:
                        augmented.update(combinations(sorted(i for i in B if fn[i]==b),2))
                    ok=True
                    for b in range(z(q)):
                        grp={i for i in range(z(p)) if fn[i]==b}
                        reach={min(grp)}
                        for _ in grp:
                            for i,j in augmented:
                                if i in grp and j in grp and (i in reach or j in reach):
                                    reach.update((i,j))
                        if reach!=grp:
                            ok=False; break
                    if not ok: continue
                    e1={pair(fn[i],fn[j]) for i,j in E if fn[i]!=fn[j]}
                    e1.update(pair(i,j) for i in D for j in qb if i!=j)
                    w=(q,tuple(sorted(e1)))
                    L[w,d]+=1
                    if w not in rules and w!=t: todo.append(w)
        rules[t]=L
    return start,rules,covers

def compute(n,G,clique,J,extra):
    start,rules,covers=G
    types=[(o,f) for o in rules for f in J
           if all(delta[o[0],g]>delta[o[0],f] for g in J[f] if rank[g]==rank[f]+1)
           and all(1+delta[q,f]>delta[o[0],f] for q in covers[o])]
    off={(o,f):z(o[0])-1-delta[o[0],f] for o,f in types}
    H=n-4; r=n-1
    W=2+r*(1+(comb(n,2)+extra).bit_length()); X=1<<W
    U={t:[None]*(H+1) for t in types}
    @cache
    def weights(ds,h):
        return [sum(c*omega(clique,h,k,d) for d,c in ds) for k in range(h+1)]
    successors={}
    for o,f in types:
        groups=defaultdict(Counter)
        for (v,d),c in rules[o].items():
            for g,mul in J[f].items():
                if (v,g) in off: groups[v,g][d]+=c*mul
        successors[o,f]=[(off[w],U[w],tuple(v.items())) for w,v in groups.items()]
    for d,h,t in sorted((h+off[t],h,t) for t in types for h in range(H+1)):
        V=[0]*d
        for j,L,ds in successors[t]:
            w=weights(ds,h)
            for k in range(min(h,d-j-1)+1):
                if w[k]: V[k+j]+=w[k]*L[k]
        v=sum((a<<(W*(d-i+1)))-a for i,a in enumerate(V) if a)
        U[t][h]=(1<<(W*d))-v//(X-1)
    val=(-1)**r*U[start,0][H]
    c=[(val>>(W*i))&(X-1) for i in range(r)]
    assert val>>(W*r)==0 and c==c[::-1] and min(c)>0
    g=[]
    for i in range((r-1)//2+1):
        g.append(c[i]-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(g)))
    return g

def lin(w,gs):
    return [sum(a*b for a,b in zip(w,col)) for col in zip(*gs)]
def sg(g,p,q):
    a,b=g[-1],1
    for v in reversed(g[:-1]):
        b*=q; a=b*v-p*a
    return (a>0)-(a<0)
def sep(gs):
    out=[Fraction(0)]; last=1
    if not all(g[0]>0 for g in gs): return []
    for e in range(-130,21):
        for i in range(32,64):
            p,q=i<<max(0,e),32<<max(0,-e)
            if all(sg(g,p,q)==-last for g in gs):
                out.append(Fraction(p,q)); last=-last
    return out

n=75
assert compute(7,graph(combinations(range(4),2),range(4)),True,
               balanced(3,3),9)==[6480,118772,159708]
cross=[(i,j) for i in (0,1) for j in (2,3)]
for name,edges,B,mu in [
    ("K2,73",cross,(0,1),2**73-1),
    ("K2,73+uv",cross+[(0,1)],(0,1),2**73),
    ("star u",[(0,1),(0,2),(0,3)],(0,),1),
]:
    start=monotonic(); G=graph(edges,B)
    def pc(a,b): return compute(n,G,False,pencils(a,b),a+b)
    def bc(m,k): return compute(n,G,False,balanced(m,k),3*m)
    samples=[pc(a,b) for a,b in ((0,0),(1,0),(0,1),(1,1))]
    C=[lin(w,samples) for w in ((1,0,0,0),(-1,1,0,0),(-1,0,1,0),(1,-1,-1,1))]
    assert C[0][0]==mu
    checks=[pc(a,b)==lin((1,a,b,a*b),C) for a,b in ((2,0),(0,3),(3,4))]
    print(name,"graphic states",len(G[1]),"two-pencil corner checks",checks,
          "gamma constant terms",[g[0] for g in C],flush=True)
    rays=[]
    for bal in (False,True):
        samples=[bc(m,m if bal else 0) for m in (3,4,5)]
        rays.append([lin(w,samples) for w in ((1,0,0),(-1,1,0),(1,-2,1))])
    m,k=7,3
    assert lin((m-k,k),[lin((1,m-3,comb(m-3,2)),R) for R in rays])==lin((m,),[bc(m,k)])
    both=rays[0]+rays[1]
    print(name,"balanced Newton constants",[g[0] for g in both],flush=True)
    for tag,fam in [("pencils",C),("balanced",both)]:
        S0=sep(fam)
        print(name,tag,"common negative gaps",len(S0)-1,
              "first/last",([str(S0[1]),str(S0[-1])] if len(S0)>1 else []),flush=True)
        if len(S0)!=37:
            print("individual changes",[len(sep([g]))-1 for g in fam],flush=True)
    print("seconds",round(monotonic()-start,1),flush=True)
```
