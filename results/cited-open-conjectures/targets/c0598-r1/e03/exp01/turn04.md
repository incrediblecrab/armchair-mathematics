```python
from itertools import combinations, permutations, product, combinations_with_replacement
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Jointly realize the replies, instead of testing each move in isolation.
# All cops in this test move on the original seed. Distinct fresh witnesses
# are WLOG: duplicate a shared witness as false twins. An induced P6 cannot
# contain two false twins, since P6 itself has no such pair.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def seed(k):
    g=[0]*8
    for u,v in [(0,1),(1,2),(2,3),(3,4),(0,5),(1,6),(2,7),(4,5),(4,6),(4,7)]+[
            e for j,e in enumerate(((5,6),(5,7),(6,7))) if k>>j&1]:
        g[u]|=1<<v
        g[v]|=1<<u
    return g

def paths(g,cap):
    # Return up to cap distinct induced P6s, up to reversal.
    ans=[]
    def walk(p,avail):
        v=p[-1]
        if len(p)==6:
            if p[0]<v: ans.append(p)
            return
        for w in bits(avail&g[v]):
            walk(p+(w,),avail&~(g[v]|(1<<w)))
            if len(ans)>=cap: return
    for v in range(len(g)):
        walk((v,),((1<<len(g))-1)^(1<<v))
        if len(ans)>=cap: break
    return ans

P4=list(combinations(range(4),2))
P5=list(combinations(range(5),2))
bad5=np.zeros((1024,32),dtype=bool)
bad4=np.zeros((64,2,16,16),dtype=bool)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e={tuple(sorted(t)) for t in zip(p,p[1:])}
    code=lambda ps: sum((v in e)<<j for j,v in enumerate(ps))
    proj=lambda n,v: sum(((i,v) in e)<<i for i in range(n))
    bad5[code(P5),proj(5,5)]=True
    bad4[code(P4),int((4,5) in e),proj(4,4),proj(4,5)]=True

def types(g):
    ms=np.arange(256)
    def proj(s):
        return sum(((ms>>v)&1)<<i for i,v in enumerate(s))
    def code(s,ps):
        return sum(((g[s[i]]>>s[j])&1)<<k for k,(i,j) in enumerate(ps))
    ok=np.ones(256,dtype=bool)
    for s in combinations(range(8),5):
        ok &= ~bad5[code(s,P5),proj(s)]
    may=np.ones((2,256,256),dtype=bool)
    for s in combinations(range(8),4):
        t=proj(s)
        f=bad4[code(s,P4)]
        for h in (0,1):
            may[h] &= ~f[h][t[:,None],t]
    return np.flatnonzero(ok).tolist(),may[0].astype(np.uint8)+2*may[1]

def fullfp(g):
    n=len(g)
    N=[t|1<<i for i,t in enumerate(g)]
    words=(n+63)//64
    W=np.array([[(v>>(64*j))&((1<<64)-1) for j in range(words)] for v in N],dtype=np.uint64)
    allv=np.array([(((1<<n)-1)>>(64*j))&((1<<64)-1) for j in range(words)],dtype=np.uint64)
    S=allv & ~(W[:,None,None,:]|W[None,:,None,:]|W[None,None,:,:])
    it=1
    while True:
        touch=np.zeros_like(S)
        for v in range(n):
            sel=(S[:,:,:,v//64] & np.uint64(1<<(v%64)))!=0
            touch[sel] |= W[v]
        for ax in range(3):
            z=np.moveaxis(touch,ax,0)
            touch=np.moveaxis(np.stack([np.bitwise_and.reduce(z[list(bits(t))],axis=0) for t in N]),0,ax)
        T=S&touch
        if np.array_equal(T,S): break
        it+=1
        S=T
    triples=list(combinations_with_replacement(range(n),3))
    return it,sum(bool(np.any(S[c])) for c in triples),len(triples)

def test(mask,seconds):
    start=monotonic()
    g=seed(mask)
    assert not paths(g,1)
    X,pair=types(g)
    N=[x|1<<i for i,x in enumerate(g)]
    obligations={}
    for c,r in [((0,1,2),4),((1,2,3),5),((0,2,3),6),((0,1,3),7)]:
        for d in sorted({tuple(sorted(t)) for t in product(*(bits(N[i]) for i in c))}):
            if N[r]&~(N[d[0]]|N[d[1]]|N[d[2]]): continue
            dom=frozenset(m for m in X if m>>r&1 and all(not (m>>v&1) for v in d))
            obligations.setdefault(dom,(c,r,d))
    domains=[]
    for dom in sorted(obligations,key=lambda t:(len(t),sorted(t))):
        if not any(prev<=dom for prev in domains): domains.append(dom)
    print("mask",mask,"distinct missing-reply domains",len(obligations),
          "inclusion-minimal sizes",[len(d) for d in domains],flush=True)
    if not domains[0]:
        print("  no extension possible:",obligations[domains[0]],flush=True)
        return
    def edge(i,j):
        if i>j: i,j=j,i
        return 1+j*(j-1)//2+i
    nmax=8+len(domains)
    last=nmax*(nmax-1)//2+1
    sels=[]
    cuts=0
    with Solver(name='g4') as sl:
        for k,dom in enumerate(domains):
            w=8+k
            opts={}
            for m in sorted(dom):
                s=last
                last+=1
                opts[m]=s
                for i in range(8):
                    e=edge(i,w)
                    sl.add_clause([-s,e if m>>i&1 else -e])
                for j,others in enumerate(sels,8):
                    for t,v in others.items():
                        h=pair[t,m]
                        if h!=3:
                            clause=[-s,-v]
                            if h: clause.append(edge(j,w) if h==2 else -edge(j,w))
                            sl.add_clause(clause)
            sl.add_clause(list(opts.values()))
            sels.append(opts)
            while monotonic()-start<seconds:
                sl.conf_budget(3000)
                sat=sl.solve_limited()
                if sat is None: continue
                if not sat:
                    print("  JOINTLY IMPOSSIBLE; first infeasible prefix",k+1,"P6 cuts",cuts,
                          "obligations",[obligations[D] for D in domains[:k+1]],flush=True)
                    return
                model=set(v for v in sl.get_model() if v>0)
                H=g+[0]*(k+1)
                for j in range(8,w+1):
                    for i in range(j):
                        if edge(i,j) in model:
                            H[i]|=1<<j
                            H[j]|=1<<i
                found=paths(H,96)
                if not found: break
                for p in found:
                    sl.add_clause([(-1 if j==i+1 else 1)*edge(p[i],p[j])
                                   for i,j in combinations(range(6),2) if max(p[i],p[j])>=8])
                cuts+=len(found)
            else:
                print("  TIME CUTOFF at prefix",k+1,"P6 cuts",cuts,flush=True)
                return
        print("  JOINTLY REALIZABLE with all seed moves; order",len(H),"P6 cuts",cuts,
              "fixed point (iteration,nonempty rows,total)",fullfp(H),"adjacency rows",H,flush=True)

for k in (2,7,0,1,4,3,6):
    test(k,34)
```
