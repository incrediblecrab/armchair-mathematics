```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product, combinations
from math import gcd, prod
from time import monotonic
import numpy as np

start = monotonic()
q, K = 3, 12
P = np.array(list(product(range(3), repeat=3)), dtype=np.int16)
place = np.array([9,3,1], dtype=np.int16)
planes = {sum(1 << int(i) for i in np.flatnonzero(P@v % 3 == c))
          for v in P[1:] for c in range(3)}
small = {0}
for y in planes:
    s = y
    while s:
        small.add(s)
        s = (s-1)&y

def orbit_reps():
    M = np.array(list(product(range(3), repeat=9)), dtype=np.int16).reshape(-1,3,3)
    M = M[(np.cross(M[:,0], M[:,1])*M[:,2]).sum(axis=1)%3 != 0]
    M = M[(M[:,1:,0]==0).all(axis=1)]
    assert len(M)==864
    def tables(perms):
        out = []
        for lo in range(0,27,7):
            a = np.zeros((1 << min(7,27-lo),len(perms)),dtype=np.int32)
            for i in range(1,len(a)):
                b = i&-i
                a[i] = a[i-b] | (np.int32(1) << perms[:,lo+b.bit_length()-1].astype(np.int32))
            out.append(a)
        return out
    gl = tables(((P@M)%3)@place)
    tr = tables(((P[:,None,:]+P[None,:,:])%3)@place)
    buf = bytearray(1<<27)
    used = np.frombuffer(buf,dtype=np.uint8)
    reps,alias = {},{}
    t = 0
    while t>=0:
        shifts = np.zeros(27,dtype=np.int32)
        for i,a in enumerate(tr):
            shifts |= a[(t>>(7*i))&127]
        orbit = np.zeros((27,len(M)),dtype=np.int32)
        for i,a in enumerate(gl):
            orbit |= a[(shifts>>(7*i))&127]
        size,rem = divmod(27*len(M),int(np.count_nonzero(orbit==t)))
        assert not rem
        reps[t] = size
        if t in small:
            alias.update(dict.fromkeys(np.unique(orbit).tolist(),t))
        used[orbit] = 1
        t = buf.find(b"\0",t+1)
    assert sum(reps.values())==1<<27 and alias.keys()==small
    return reps,alias

reps,alias = orbit_reps()
def spanning(t):
    return sum(bool(t & (511<<(9*i))) for i in range(3))>=2
print("F3 full line x0=x1=0, thin only in affine chart x0=1; chart-stabilizer orbits:",
      sum(spanning(t) for t in reps), "labelled admissible:",
      sum(m for t,m in reps.items() if spanning(t)), "elapsed", round(monotonic()-start,1), flush=True)

@cache
def points(d):
    return [v for v in product(range(3),repeat=d) if next((a for a in v if a),0)==1]
def norm(v):
    a=next((x for x in v if x),0)
    return tuple(a*x%3 for x in v)

class Geometry:
    def __init__(self,d):
        p = points(d)
        self.n = n = len(p)
        ix = {v:i for i,v in enumerate(p)}
        self.sub = []
        for e in range(d):
            for piv in combinations(range(d),e):
                slots=[(i,j) for i,a in enumerate(piv) for j in range(a+1,d) if j not in piv]
                for vals in product(range(3),repeat=len(slots)):
                    rows=[[int(a==j) for j in range(d)] for a in piv]
                    for (i,j),v in zip(slots,vals): rows[i][j]=v
                    loc={0:0}; y=0
                    for b,w in enumerate(points(e)):
                        v=norm(tuple(sum(w[i]*rows[i][j] for i in range(e))%3 for j in range(d)))
                        i=ix[v]; y|=1<<i
                        loc.update({x|(1<<i):z|(1<<b) for x,z in loc.items()})
                    self.sub.append((e,y,loc))
        if d==4: return
        if not d:
            self.code,self.ids,self.states=[0],[0],[(0,0)]
            return
        nz=[v for v in product(range(3),repeat=d) if any(v)]
        mats=np.array(list(product(p,*([nz]*(d-1)))),dtype=np.int32)
        vals=np.array(p,dtype=np.int32)@mats%3
        lookup=np.array([ix.get(norm(v),-1) for v in product(range(3),repeat=d)],dtype=np.int32)
        perms=lookup[vals@np.array([3**i for i in reversed(range(d))])]
        perms=perms[(perms>=0).all(axis=1)]
        def table(lo,hi):
            a=np.zeros((1<<(hi-lo),len(perms)),dtype=np.int32)
            for i in range(1,len(a)):
                b=i&-i
                a[i]=a[i-b] | (1<<perms[:,lo+b.bit_length()-1])
            return a
        cut=(n+1)//2
        l,h=table(0,cut),table(cut,n)
        def images(i): return l[i&((1<<cut)-1)] | h[i>>cut]
        code=np.zeros(1<<n,dtype=np.int32)
        for m in range(1,1<<n):
            b=m&-m; code[m]=code[m-b]+3**(b.bit_length()-1)
        ids=np.full(3**n,-1,dtype=np.int32)
        hyps=[y for e,y,_ in self.sub if e==d-1]
        span=[all(m&~y for y in hyps) for m in range(1<<n)]
        used=np.zeros(1<<n,dtype=bool); states=[]
        for f in range(1<<n):
            if used[f]: continue
            fi=images(f); used[fi]=True
            cf=code[fi]; comp=((1<<n)-1)^f; t=comp
            while True:
                if span[f|t] and ids[code[f]+2*code[t]]<0:
                    ids[cf+2*code[images(t)]]=len(states)
                    states.append((f,t))
                if not t: break
                t=(t-1)&comp
        self.code,self.ids,self.states=code,ids,states

G=[Geometry(d) for d in range(5)]
bound=prod((3**i-1)//2 for i in range(1,K+5))
bits=bound.bit_length()+1
B=1<<bits
D=[1,1]
for c in range(2,K+5): D.append(D[-1]-B*D[-2])

@cache
def gb(n,j):
    if not 0<=j<=n: return 0
    if not j: return 1
    return gb(n-1,j-1)+3**j*gb(n-1,j)
@cache
def weights(d,e,h):
    ret=[]
    for k in range(K+1):
        row=[]
        for j in range(k-h+1):
            c=d+k-e-j
            if c<=0: continue
            m=(-1 if c%2==0 else 1)*gb(k,j)*prod(3**(k-j)-3**a for a in range(h))
            row.append((j,m*D[c],m*D[c-1]))
        ret.append(row)
    return ret
def lin(terms):
    out=[0]*(2*K+2)
    for a,m in terms:
        for i,x in enumerate(a): out[i]+=m*x
    return out

class Record:
    def __init__(self,d,f,sub,kid,selfs):
        self.d=d; self.pc={}; self.wc={}
        self.kids=[(v,h,m) for (v,h),m in kid.items()]
        rhs=lin([(v.whole(d),m) for v,m in sub.items()]+
                [(v.part(d,h),m) for v,h,m in self.kids])
        self.kids.extend((self,h,m) for h,m in selfs.items())
        A,H=rhs[:K+1],rhs[K+1:]
        if not d: A[0]=H[0]=1
        for k in range(1,K+1):
            if not f:
                A[k]=H[k]=0
                continue
            for h,m in selfs.items():
                for j,wa,wh in weights(d,d,h)[k]:
                    b=A[j]*m
                    A[k]+=b*wa; H[k]+=b*wh
        self.A,self.H=A,H
    def part(self,d,h):
        key=(d,h)
        if key not in self.pc:
            w=weights(d,self.d,h)
            self.pc[key]=tuple(sum(self.A[z[0]]*z[l] for z in row)
                               for l in (1,2) for row in w)
        return self.pc[key]
    def whole(self,d):
        if d not in self.wc:
            self.wc[d]=lin([(v.part(d,h),m) for v,h,m in self.kids])
        return self.wc[d]

lower=[]
def getlower(d,f,t):
    g=G[d]
    i=g.ids[g.code[f]+2*g.code[t]]
    if i<0: return None
    v=lower[d][i]
    assert v is not None
    return v
for d,g in enumerate(G[:4]):
    arr=[None]*len(g.states); lower.append(arr)
    for i,(f,t) in sorted(enumerate(g.states),key=lambda p:p[1][1].bit_count()):
        sub,kid,selfs=Counter(),Counter(),Counter({0:1})
        for e,y,loc in g.sub:
            v=getlower(e,loc[f&y],loc[t&y])
            if v is not None: sub[v]+=1
            if t&y==t: selfs[d-e]+=1
            else:
                v=getlower(d,f,t&y)
                if v is not None: kid[v,d-e]+=1
        arr[i]=Record(d,f,sub,kid,selfs)

F=sum(1<<i for i,v in enumerate(points(4)) if v[:2]==(0,0))
assert points(4)[13:]==[(1,)+tuple(map(int,v)) for v in P]
topsub=[]
for e,y,loc in G[4].sub:
    g=G[e]; m=y>>13
    locs={v>>13:getlower(e,loc[F&y],w) for v,w in loc.items() if not (v&8191)}
    topsub.append((4-e,m,locs))
smallcache={}
def top(t):
    if t in smallcache: return smallcache[t]
    sub,kid,selfs=Counter(),Counter(),Counter({0:1})
    for h,m,loc in topsub:
        s=t&m
        v=loc[s]
        if v is not None: sub[v]+=1
        if s==t: selfs[h]+=1
        elif spanning(s):
            kid[top(alias[s]),h]+=1
    v=Record(4,F,sub,kid,selfs)
    if t in small: smallcache[t]=v
    else: v.kids.clear()
    return v

def prim(a):
    while a and not a[-1]: a.pop()
    if not a: return []
    g=gcd(*a)
    return [x//g for x in a]
def roots(p):
    seq=[prim(list(p))]; b=prim([i*p[i] for i in range(1,len(p))])
    while b:
        a=seq[-1][:]
        seq.append(b)
        while len(a)>=len(b):
            h=len(a)-len(b); c=a[-1]*(1 if b[-1]>0 else -1)
            a=prim([abs(b[-1])*x-(c*b[i-h] if i>=h else 0) for i,x in enumerate(a)])
        b=[-x for x in a]
    if len(seq[-1])>1:
        from sympy import Poly, symbols
        sf=Poly.from_list(list(reversed(p)),gens=symbols('z')).sqf_part()
        return roots(tuple(map(int,reversed(sf.all_coeffs()))))
    def var(s):
        s=[x>0 for x in s if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(p)-1,var([b[-1]*(-1)**(len(b)-1) for b in seq])-var([b[0] for b in seq])

seen=[set() for _ in range(K-1)]; hist=[Counter() for _ in seen]
best=None
for t,m in reps.items():
    if not spanning(t): continue
    rec=top(t)
    for k in range(2,K+1):
        v=rec.H[k]
        p=tuple((v>>(bits*i))&(B-1) for i in range((k+3)//2+1))
        assert all(0<u<=bound for u in p) and v==sum(u<<(bits*i) for i,u in enumerate(p))
        if p not in seen[k-2]:
            d,z=roots(p)
            if d!=z:
                print("CANDIDATE F3 full x0=x1=0; affine thin mask t, rank, gamma, square-free degree, negative roots:",
                      t,k+4,p,d,z,flush=True)
                raise SystemExit
            seen[k-2].add(p)
            hist[k-2][(len(p)-1,d,z)]+=1
        if k==2:
            a,b,c=p; row=(Fraction(4*a*c,b*b),t,m,p)
            if best is None or row>best: best=row
print("rank 6..16: (degree, square-free degree, negative roots) -> distinct gamma:",
      [dict(h) for h in hist])
print("rank-6 maximum (ratio, affine thin mask, multiplicity, gamma):",best,
      "elapsed",round(monotonic()-start,1),flush=True)

# Floating roots only nominate rational separators. Accept them only after
# exact sign evaluations on every distinct gamma polynomial in the stratum.
for r,polys in enumerate(seen,6):
    d=(r-1)//2
    lo=np.full(d,np.inf); hi=np.zeros(d)
    for p in polys:
        a=np.sort(-np.roots(np.array(p[::-1],dtype=float)).real)
        lo=np.minimum(lo,a); hi=np.maximum(hi,a)
    grid=sorted({Fraction(a,1<<j) for j in range(10) for a in range(1,1000)},
                key=lambda f:(f.denominator,f.numerator))
    seps=[]
    for i in range(d-1):
        x=next((x for x in grid if hi[i]<float(x)<lo[i+1]),None)
        if x is None: break
        seps.append(x)
    if len(seps)!=d-1:
        print("rank",r,"no common dyadic list selected")
        continue
    minima=[]
    for i,x in enumerate(seps,1):
        a,b=-x.numerator,x.denominator
        minima.append(min((-1)**i*sum(c*a**j*b**(d-j) for j,c in enumerate(p)) for p in polys))
    assert min(minima)>0
    print("rank",r,"common exact separators -t:",tuple(map(str,seps)),
          "smallest denominator-cleared signed value:",min(minima),flush=True)
```
