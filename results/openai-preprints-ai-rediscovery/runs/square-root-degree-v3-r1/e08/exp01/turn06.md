```python
from math import comb, gcd
from itertools import permutations
from collections import defaultdict, Counter
import networkx as nx
import numpy as np

# Lift the unique order-8 D=9 shell survivor to its first nonradial
# harmonic component. Put h(H)=5*(adjacent edge pairs)-4*(disjoint pairs).
# The pair weights sum to zero over the pairs containing any one edge.
# Consequently h(H^c)=h(H), and for any edge set J of size j<=9,
#   sum_{H >= J} h(H) z^|H| = h(J) z^j (1+z)^(28-j-2).
# Indeed the sums of pair weights inside J, straddling J, and outside J
# are h(J), -2h(J), h(J), respectively.
#
# The candidate L has L_{28-k}=N_k-L_k. Replace b(H) by
# B(H)=b(H)+1-b(H^c) (values 0,1,2). Its shell mass is 2L_k.
# Y_k=sum_{|H|=k} B(H)h(H) is antisymmetric under k <-> 28-k.
# Its polynomial is z²(1+z)^17 times an antisymmetric septic, so
# Y_2,Y_3,Y_4,Y_5 suffice to recover EVERY Y_k.
n,D=28,9
L=[1,28,210,700,2520,23940,177870,840500,2767065,6793640,12978140,
   19806360,24509240,24690120,20058300,12752040,5912515,1667820,
   144970,113260,341040,343540,198870,74340,17955,2576,168,0,0]
N=[comb(n,k) for k in range(n+1)]
assert all(L[k]+L[n-k]==N[k] for k in range(n+1))

def ei(i,j):
    a,b=sorted((i,j))
    return b*(b-1)//2+a
def edges(m):return [(i,j) for j in range(m) for i in range(j)]
def mask(E):return sum(1<<ei(i,j) for i,j in E)
def inventory():
    gs=[g for g in nx.graph_atlas_g() if len(g)==7]
    parent=np.array([mask(g.edges()) for g in gs],np.int32)
    perms=np.array(list(permutations(range(7))),np.int32)
    pe=np.array([[1<<ei(p[i],p[j]) for i,j in edges(7)] for p in perms],np.int32)
    inv=np.argsort(perms,axis=1)
    back=np.zeros((5040,128),np.uint8)
    for s in range(1,128):
        b=s&-s
        back[:,s]=back[:,s-b] | (1<<inv[:,b.bit_length()-1])
    ci=np.full(1<<21,-1,np.int16);pi=np.zeros(1<<21,np.int16)
    seq=np.arange(5040,dtype=np.int16)
    stars=np.zeros((len(gs),128),np.uint8);sz=np.zeros(len(gs),np.int32)
    for g,M in enumerate(parent):
        ix=[i for i in range(21) if (M>>i)&1]
        images=np.bitwise_or.reduce(pe[:,ix],axis=1,initial=0)
        aut=np.flatnonzero(images==M)
        sz[g]=5040//len(aut)
        ci[images],pi[images]=g,seq
        stars[g]=back[aut].min(axis=0)
    assert np.all(ci>=0)
    def canon(H):
        H=np.asarray(H,dtype=np.int32)
        key=np.full(len(H),2**30,np.int32)
        for r in range(8):
            def sw(i):return 7 if i==r else r if i==7 else i
            M=np.zeros_like(H)
            for t,(i,j) in enumerate(edges(8)):
                M|=((H>>t)&1)<<ei(sw(i),sw(j))
            lo,hi=M&((1<<21)-1),M>>21
            g=ci[lo].astype(np.int32)
            key=np.minimum(key,128*g+stars[g,back[pi[lo],hi]])
        return key
    H=((np.arange(128,dtype=np.int32)[None,:]<<21)|parent[:,None]).ravel()
    keys,idx=np.unique(canon(H),return_inverse=True)
    sizes=np.zeros(len(keys),np.int64)
    np.add.at(sizes,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,sizes))==1<<28
    reps=parent[keys//128]|((keys%128)<<21)
    return canon,list(zip(map(int,keys),map(int,reps),map(int,sizes)))

canon,orbs=inventory()
fixed=[]
for p in (5,7):
    fringe=edges(8-p)
    for F in range(1<<len(fringe)):
        fe=[(p+i,p+j) for a,(i,j) in enumerate(fringe) if F>>a&1]
        big=[mask({tuple(sorted((i,(i+d)%p))) for i in range(p)})
             for d in range(1,(p+1)//2)]
        big += [mask([(i,v) for i in range(p)]) for v in range(p,8)]
        for u in range(1<<len(big)):
            H=mask(fe)|sum(b for j,b in enumerate(big) if u>>j&1)
            bit=int(len(fe)<=1) if p==5 else int(not (u>>(len(big)-1)&1))
            fixed.append((H,bit))
pins={}
for key,(_,b) in zip(canon([h for h,_ in fixed]),fixed):
    assert pins.setdefault(int(key),b)==b
assert len(pins)==64

base=[0]*29; bh=[0]*29
free=[[] for _ in N]
e8=edges(8)
for key,H,s in orbs:
    k=H.bit_count()
    deg=[0]*8
    for t,(u,v) in enumerate(e8):
        if H>>t&1:deg[u]+=1;deg[v]+=1
    h=9*sum(comb(d,2) for d in deg)-4*comb(k,2)
    if key in pins:
        base[k]+=s*pins[key];bh[k]+=s*h*pins[key]
    else: free[k].append((s,h))
assert all(sum(s for s,_ in free[k])+base[k]+base[n-k]==N[k] for k in range(29))

# Exact allocation with the known L_k for low shells. Each copy of b (the
# original and its complemented/reflected counterpart) must allocate separately.
def partial(rows):
    a=defaultdict(set)
    a[0].add(0)
    for s,h in rows:
        old=[(x,tuple(y)) for x,y in a.items()]
        for x,y in old:a[x+s].update(v+s*h for v in y)
    return a
def choices(k):
    rows=free[k];m=len(rows)//2
    a,b=partial(rows[:m]),partial(rows[m:])
    mass=L[k]-base[k]
    result={bh[k]+v+w for i,vs in a.items() for v in vs for w in b.get(mass-i,())}
    return sorted({v+w for v in result for w in result})
opts=[choices(k) for k in range(2,6)]
print("exact doubled harmonic choices, k=2..5",
      [(len(x),min(x),max(x)) for x in opts],flush=True)

# For each inner shell tighten the interval by packing lower/upper h first
# allowing fractional orbits. Also enforce the full two-dimensional integer
# lattice of columns (s,s*h) after accounting for the pinned contributions.
def eg(a,b):
    if b==0:return (a,1,0)
    g,u,v=eg(b,a%b)
    return (g,v,u-(a//b)*v)
def constraints(k):
    rows=free[k]
    mass=2*(L[k]-base[k])
    def extrem(reverse):
        left=mass;ans=2*bh[k]
        for s,h in sorted(rows,key=lambda a:a[1],reverse=reverse):
            t=min(left,2*s)
            ans+=t*h;left-=t
        assert left==0
        return ans
    g=y=M=0
    for s,h in rows:
        gg,u,v=eg(g,s)
        M=gcd(M,(s//gg)*y-(g//gg)*s*h)
        y=u*y+v*s*h;g=gg
        if M:y%=M
    assert g>0 and mass%g==0
    offset=2*bh[k]+y*(mass//g)
    assert all(not M or (s*h-y*(s//g))%M==0 for s,h in rows)
    return extrem(False),extrem(True),offset,M
cs={k:constraints(k) for k in range(6,15)}
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def interpol(low):
    q=[]
    for i,y in enumerate(low):
        q.append(y-sum(a*C(17,i-j) for j,a in enumerate(q)))
    q+=list(-a for a in reversed(q))
    return [sum(a*C(17,k-2-j) for j,a in enumerate(q)) for k in range(29)]
P=[interpol([int(i==j) for i in range(4)]) for j in range(4)]
assert all(p[k]==-p[n-k] for p in P for k in range(29))
Y5=np.array(opts[3],dtype=np.int64)
# All projected magnitudes are comfortably below int64.
assert max(sum(max(map(abs,a))*abs(p[k]) for a,p in zip(opts,P))
           for k in range(29)) < 2**62

stages=Counter();examples=[]
for v2 in opts[0]:
    for v3 in opts[1]:
        for v4 in opts[2]:
            ok=np.ones(len(Y5),dtype=bool)
            stages["input"]+=len(Y5)
            for k in (10,9,8,7,6,11,12,13,14):
                low,high,off,mod=cs[k]
                y=v2*P[0][k]+v3*P[1][k]+v4*P[2][k]+Y5*P[3][k]
                ok &= (low<=y)&(y<=high)
                if mod:ok &= (y-off)%mod==0
                else:ok &= y==off
                stages[k]+=int(ok.sum())
            for i in np.flatnonzero(ok)[:max(0,5-len(examples))]:
                examples.append((v2,v3,v4,int(Y5[i])))
print("filter counts",list(stages.items()),"survivors (first five)",examples,flush=True)
```
