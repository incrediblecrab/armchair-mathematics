```python
import math, time, threading
from collections import Counter, deque
from itertools import combinations
from functools import lru_cache
from pysat.solvers import Glucose4

# Search the same odd invariant Boolean tables in their integer Walsh coordinates:
# q_S=16*fhat(S) is integral by Boolean Mobius inversion at degree <=5.
# Conversely the inverse transform takes odd integer values iff its constant
# term is 1 mod 2 and every nonconstant 0/1 monomial coefficient is even.
# With sum_S q_S^2 <= 256, Parseval then forces every value to be +1 or -1.

def make_data(n, groups):
    def key(x):
        k=[]
        for b,h,mode in groups:
            a=[]
            for _ in range(h):
                u=x% (1<<b); x >>= b
                if mode=='s': a.append(u.bit_count())
                else: a.append(min(((u<<j)|(u>>(b-j)))% (1<<b) for j in range(b)))
            k.extend(sorted(a))
        return tuple(k)
    reps={}; counts=Counter(); col_of={}
    for r in range(6):
        for I in combinations(range(n),r):
            x=sum(1<<i for i in I); k=key(x)
            reps.setdefault(k,x); counts[k]+=1
            if r%2: col_of[x]=k
    ck=[k for k,x in reps.items() if x.bit_count()%2]
    ci={k:j for j,k in enumerate(ck)}
    rk=[k for k,x in reps.items() if x.bit_count()<5]
    ri={reps[k]:i for i,k in enumerate(rk)}
    C=[Counter() for k in rk]
    for x,k in col_of.items():
        t=x
        while True:
            if t in ri: C[ri[t]][ci[k]]+=1
            if t==0: break
            t=(t-1)&x
    return (ck,[counts[k] for k in ck],[reps[k].bit_count() for k in ck],
            [(reps[k].bit_count(),row) for k,row in zip(rk,C)],key)

@lru_cache(None)
def profiles(n):
    def K(j,r):
        return sum((-1)**i*math.comb(r,i)*math.comb(n-r,j-i)
                   for i in range(max(0,j-n+r),min(j,r)+1))
    layers=[(math.comb(n,j),[K(j,r) for r in (1,3,5)]) for j in range(n//2+1)]
    out=[]
    for a in range(36,math.isqrt(256*n)+1):
        m=math.isqrt(256*math.comb(n,3))
        for b in range(-m,m+1):
            for eps in (-16,16):
                p=(a,b,eps-a-b)
                for size,v in layers:
                    L=sum(t*u for t,u in zip(p,v))
                    if abs(L)>16*size or (L-16*size)%32: break
                else: out.append(p)
    return out

class CNF:
    def __init__(self):
        self.n=1; self.cs=[[1]]
        self.cache={}
    def new(self):
        self.n+=1; return self.n
    def lor(self,a):
        a=tuple(sorted(set(a)-{-1}))
        if 1 in a or any(-i in a for i in a): return 1
        if not a: return -1
        if len(a)==1: return a[0]
        if a not in self.cache:
            v=self.new()
            self.cs.extend([[-i,v] for i in a]); self.cs.append([-v,*a])
            self.cache[a]=v
        return self.cache[a]
    def xor(self,a,b):
        if abs(a)==1: return -b if a==1 else b
        if abs(b)==1: return -a if b==1 else a
        if a==b: return -1
        if a==-b: return 1
        v=self.new()
        self.cs.extend([[a,b,-v],[-a,-b,-v],[-a,b,v],[a,-b,v]])
        return v
    def maj(self,a,b,c):
        if a==b or a==c or b==-c: return a
        if b==c or a==-c: return b
        if a==-b: return c
        for u,v,w in ((a,b,c),(b,a,c),(c,a,b)):
            if u==1: return self.lor([v,w])
            if u==-1: return -self.lor([-v,-w])
        v=self.new()
        self.cs.extend([[-a,-b,v],[-a,-c,v],[-b,-c,v],
                        [a,b,-v],[a,c,-v],[b,c,-v]])
        return v
    def addbits(self,cols):
        out=[]
        for j,L in enumerate(cols):
            q=deque(x for x in L if x!=-1)
            while len(q)>1:
                a,b=q.popleft(),q.popleft()
                c=q.popleft() if q else -1
                if j+1<len(cols): cols[j+1].append(self.maj(a,b,c))
                q.append(self.xor(self.xor(a,b),c))
            out.append(q[0] if q else -1)
        return out

def solve(groups,seconds):
    n=sum(b*h for b,h,mode in groups)
    ck,w,deg,rows,key=make_data(n,groups)
    p=profiles(n)
    M=min(a for a,b,c in p); cap=256+4*n-4*M
    H=CNF(); D=[]; leaves=[]
    for j,(u,r) in enumerate(zip(w,deg)):
        center=2 if r==1 else 0
        radius=math.isqrt(cap//u)
        # Flip all coordinates in a singleton orbit together to make q_i >= 0.
        # This preserves oddness, degree and invariance, and can only increase T.
        dom=range(max(0,center-radius) if r==1 else -radius,center+radius+1)
        v={k:H.new() for k in dom}
        H.cs.append(list(v.values()))
        H.cs.extend([[-a,-b] for a,b in combinations(v.values(),2)])
        D.append(v)
        costs={u*(k-center)**2 for k in v}-{0}
        if costs:
            leaves.append({i:H.lor([a for k,a in v.items() if u*(k-center)**2>=i])
                           for i in sorted(costs)})
    def bits(row,B):
        cols=[[] for _ in range(B)]
        for j,c in row.items():
            for i in range(B):
                on=[]; off=[]
                for k,v in D[j].items():
                    (on if ((c*k)>>i)&1 else off).append(v)
                cols[i].append(H.lor(on) if len(on)<=len(off) else -H.lor(off))
        return H.addbits(cols)
    for r,row in rows:
        v=bits(row,5-r)
        H.cs.extend([[a if (r==0 and i==4) else -a] for i,a in enumerate(v)])
    level=[]
    for r in (1,3,5):
        row={j:u for j,u in enumerate(w) if deg[j]==r}
        B=sum(w[j]*max(D[j]) for j in row).bit_length() if r==1 else 7
        level.append(bits(row,B))
    # Generalized totalizer for sum w*(q-2*1_{singleton})^2.
    while len(leaves)>1:
        leaves.sort(key=len,reverse=True)
        a,b=leaves.pop(),leaves.pop()
        out={}
        def atom(z):
            if z not in out: out[z]=H.new()
            return out[z]
        for z,v in list(a.items())+list(b.items()): H.cs.append([-v,atom(z)])
        sb=sorted(b.items())
        for i,v in a.items():
            for j,u in sb:
                if i+j>cap:
                    H.cs.append([-v,-u]); break
                H.cs.append([-v,-u,atom(i+j)])
        ks=sorted(out)
        H.cs.extend([[-out[j],out[i]] for i,j in zip(ks,ks[1:])])
        leaves.append(out)
    top=leaves[0]
    options=[]
    for pr in p:
        z=H.new(); options.append(z)
        for t,bs in zip(pr,level):
            for i,v in enumerate(bs): H.cs.append([-z,v if (t>>i)&1 else -v])
        lim=256+4*n-4*pr[0]
        for i in sorted(top):
            if i>lim:
                H.cs.append([-z,-top[i]]); break
    H.cs.append(options)
    with Glucose4(bootstrap_with=H.cs) as S:
        alarm=threading.Timer(seconds,S.interrupt); alarm.daemon=True; alarm.start()
        try: ok=S.solve_limited(expect_interrupt=True)
        finally: alarm.cancel(); alarm.join()
        print(n,groups,'Fourier orbits',len(w),'CNF',H.n,len(H.cs),
              'result',('OPEN' if ok is None else 'HIT' if ok else 'EXACT EXCLUSION'),
              'conflicts',S.accum_stats()['conflicts'],flush=True)
        if ok:
            import numpy as np
            model=set(S.get_model())
            q=[next(k for k,v in d.items() if v in model) for d in D]
            m=dict(zip(ck,q)); N=1<<n
            F=np.array([m.get(key(x),0) for x in range(N)],dtype=np.int64)
            def fw(a):
                for i in range(n):
                    t=a.reshape(-1,2,1<<i)
                    u,v=t[:,0].copy(),t[:,1].copy()
                    t[:,0],t[:,1]=u+v,u-v
            f=F.copy(); fw(f)
            assert np.all(abs(f)==16)
            f//=16; fw(f)
            assert np.array_equal(f*16,N*F) and f[0]==0
            d=max(x.bit_count() for x in range(N) if f[x])
            T=sum(int(f[1<<i]) for i in range(n))
            assert T>0 and T*T>d*N*N
            print('VERIFIED HIT',n,d,T,N,'nonzero q orbits',
                  [(k,v) for k,v in zip(ck,q) if v],flush=True)
            return True

cases=[
 [(4,3,'s'),(5,1,'s')],[(3,3,'s'),(4,2,'s')],
 [(4,1,'s'),(4,3,'s'),(1,1,'s')],[(4,2,'s'),(4,2,'s'),(1,1,'s')],
 [(3,2,'s'),(3,3,'s'),(2,1,'s')],[(2,5,'s'),(2,3,'s'),(1,1,'s')],
 [(2,4,'s'),(2,4,'s'),(1,1,'s')],[(5,2,'s'),(5,1,'s'),(2,1,'s')],
 [(5,2,'s'),(4,1,'s'),(3,1,'s')],[(4,1,'s')]*3+[(5,1,'s')],
 [(4,4,'c'),(1,1,'s')],[(4,2,'c'),(4,2,'c'),(1,1,'s')],
 [(4,3,'c'),(5,1,'c')],[(3,4,'s'),(5,1,'c')],
 [(5,3,'c'),(2,1,'s')],[(3,3,'s'),(4,2,'c')]]
start=time.monotonic()
for g in cases:
    if time.monotonic()-start>265: break
    if solve(g,14): break
```
