```python
from functools import cache
from itertools import chain
from math import comb, gcd
from fractions import Fraction as F
from collections import defaultdict, Counter
import time
import numpy as np
import sympy as sp

start = time.monotonic()
w = sp.Symbol("w")

@cache
def numerator(k,h):
    if k == 0:
        return {(0,0):1}
    d = defaultdict(int)
    terms = ((0,1,1),(2,1,1),(1,0,1)) if h else ((0,0,1),(2,0,1),(1,1,4))
    for (a,i),v in numerator(k-1,max(0,h-1)).items():
        for b,j,c in terms:
            d[a+b,i+j] += c*v
    return dict(d)

@cache
def nums(k,h,j):
    d = defaultdict(int)
    for (a,i),v in numerator(k,h).items():
        if a:
            for (b,z),u in numerator(j,j).items():
                d[a+b,i+z] += a*v*u
    return numerator(k+j,h+j),dict(d)

@cache
def den(d,n):
    if n < 0 or n%2: return 0
    return comb(d+n//2-1,n//2) if d else int(n==0)

@cache
def extraction(k,h,j,q):
    f,df = nums(k,h,j)
    d = 2*(k+j)
    X = [0]*(k+j+1)
    Y = X.copy()
    for (a,i),v in f.items():
        X[i] += v*den(d,q-a)
        if j: Y[i] += 4*k*v*den(d+1,q-a-2)
    if j:
        for (a,i),v in df.items(): Y[i] += v*den(d,q-a)
    return tuple((i,x,y) for i,(x,y) in enumerate(zip(X,Y)) if x or y)

@cache
def column(k,h,j,r,e):
    q = r-j
    if j and e+q<j: return ()
    v = comb(e+q-1,j-1) if j else 1
    ans = []
    for i,X,Y in extraction(k,h,j,q):
        if j:
            x,rem = divmod(v*(e*X+Y),j)
            assert rem == 0
        else: x = X
        if x: ans.append((i,x))
    return tuple(ans)

class Pullback:
    def __init__(self,s):
        self.s = s
        self.K = 6+s
        self.R = 12+s
        self.matrices = {}
        self.witness = (F(1,16),F(1)) if not s else (F(1,10),F(4,3))
    def cap(self,m):
        return min(m,self.R+((m-self.R)&1))
    @cache
    def base(self,m,k):
        p = max(1,2*k-1,self.R-m)
        return p+((self.s-m-p)&1)
    @cache
    def layout(self,m):
        return tuple((k,h,u) for k in range(1,self.K+1)
                     for h in range((self.s-m)&1,k+1,2) for u in range(self.K-k+1))
    @cache
    def index(self,m):
        return {key:i for i,key in enumerate(self.layout(m))}
    def terminal(self):
        W = np.zeros((len(self.layout(0)),4),object)
        for j in range(4): W[self.index(0)[self.K,self.s+2*j,0],j] = 1
        return W
    def matrix(self,m,r):
        K = self.K
        child = self.cap(m+r)
        n = len(self.layout(child))
        cols = self.index(m)
        empty = m+r>=self.R and (m+r-self.s)%2==0
        a = np.zeros((n+int(empty),len(cols)),object)
        states = [(k,h,self.base(child,k),K-k,i) for i,(k,h,u)
                  in enumerate(self.layout(child)) if u==0]
        if empty: states.append((0,0,0,0,n))
        for k,h,p0,deg,idx in states:
            vals = []
            for du in range(deg+1):
                p = p0+2*du
                e = p+1-2*k
                row = [0]*len(cols)
                for j in range(min(r,K-k)+1):
                    l = k+j
                    if not l: continue
                    t = (p+r-self.base(m,l))//2
                    if t<0: continue
                    entries = column(k,h,j,r,e)
                    if not entries: continue
                    v = binoms(t,min(t,K-l))
                    for i,c in entries:
                        pos = cols[l,i,0]
                        row[pos:pos+len(v)] = [c*z for z in v]
                vals.append(row)
            vals = np.array(vals,object)
            for u in range(deg+1):
                a[idx+u] = vals[0]
                vals = vals[1:]-vals[:-1]
        return a
    def op(self,m,r,tail):
        m = self.cap(m)
        key = (m,r,tail)
        if key in self.matrices: return self.matrices[key]
        if tail:
            v = np.stack([self.matrix(m,r+2*j) for j in range(3*self.K+1)])
            blocks = []
            while len(v):
                blocks.append(v[0].copy())
                v = v[1:]-v[:-1]
            a = np.vstack(blocks)
        else:
            a = self.matrix(m,r)
        rr,cc = np.nonzero(a)
        rows,idx = np.unique(rr,return_index=True)
        vv = a[rr,cc]
        positive = all(v>=0 for v in vv)
        bound = int(max(map(abs,vv),default=0)).bit_length()+a.shape[1].bit_length()+1
        z = (len(a),rows,idx,cc,vv,positive,bound)
        self.matrices[key] = z
        return z
    def pull(self,m,r,W,tail=False):
        n,rows,idx,cc,vv,positive,bound = self.op(m,r,tail)
        Z = np.zeros((n,4),object)
        if not len(idx): return Z
        if not positive:
            Z[rows] = np.add.reduceat(vv[:,None]*W[cc],idx,axis=0)
            return Z
        bits = bound+int(max(W.flat)).bit_length()
        base = 1<<bits
        pack = ((W[:,3]*base+W[:,2])*base+W[:,1])*base+W[:,0]
        result = np.add.reduceat(vv*pack[cc],idx)
        for j in range(4):
            Z[rows,j] = result & (base-1)
            result = result >> bits
        assert not np.any(result)
        return Z
    def actual(self,parts):
        W = self.terminal()
        m = 0
        for r in reversed(parts):
            Z = self.pull(m,r,W)
            m += r
            W = Z[:len(self.layout(self.cap(m)))]
        assert len(Z)>len(W)
        return tuple(map(int,Z[-1]))

@cache
def binoms(t,u):
    return tuple(comb(t,i) for i in range(u+1))

def disc(D):
    A,B,C,E = D
    return B*B*C*C-4*E*B**3-4*A*C**3-27*A*A*E*E+18*A*B*C*E

@cache
def roots(D,bits):
    A,B,C,E = D
    if not B or not C or (disc(D)<0 if E else B*B<4*A*C):
        return None
    P = sp.Poly.from_list([-E,C,-B,A],gens=w,domain=sp.ZZ)
    out = []
    for (l,h),mult in P.intervals(eps=sp.Rational(1,1<<bits)):
        out.extend([(F(l),F(h))]*mult)
    assert len(out)==P.degree() and all(l>=0 for l,h in out)
    if not E: out.append((None,None))
    return out

def rational(lo,hi):
    if hi is None: return lo+1
    if lo==hi: return lo
    m = (lo+hi)/2
    for d in (16,64,256,1024,65536):
        f = m.limit_denominator(d)
        if lo<f<hi: return f
    return m

def fit(active):
    for bits in (14,32,80):
        rr = [roots(D,bits) for D in active]
        if any(z is None for z in rr): return None
        cand = []
        for j in (0,1):
            lo = max(z[j][0] for z in rr)
            hi = min((z[j+1][1] for z in rr if z[j+1][1] is not None),default=None)
            if hi is not None and (hi<=0 or lo>hi): return None
            lo = max(z[j][1] for z in rr)
            hi = min((z[j+1][0] for z in rr if z[j+1][0] is not None),default=None)
            if hi is not None and lo>hi: break
            cand.append(rational(lo,hi))
        if len(cand)==2 and 0<cand[0]<cand[1]: return tuple(cand)
    return None

def eval_at(Z,f):
    p,q = f.numerator,f.denominator
    return Z[:,0]*q**3-Z[:,1]*(p*q*q)+Z[:,2]*(p*p*q)-Z[:,3]*p**3

def separate(Z,initial):
    assert np.min(Z)>=0
    a,b = initial
    active = set()
    while True:
        bad1 = np.flatnonzero(eval_at(Z,a)>0)
        bad2 = np.flatnonzero(eval_at(Z,b)<0)
        if not len(bad1) and not len(bad2): return a,b
        old = len(active)
        for bad in (bad1,bad2):
            for i in chain(bad[:2],bad[-2:]):
                D = tuple(map(int,Z[i]))
                c = gcd(*D)
                active.add(tuple(x//c for x in D))
        assert old<len(active)
        ab = fit(active)
        if ab is None: return None
        a,b = ab

def check_actual(parts,D):
    A,B,C,E = D
    if E and disc(D)<0 or not E and B*B<4*A*C:
        t = sp.Symbol("t")
        P = sp.Poly(sum(x*t**j*(1+t)**(6-2*j) for j,x in enumerate(D)),t)
        Q = P.sqf_part()
        print("COUNTEREXAMPLE",parts,sum(parts)//2-6,D,P.as_expr(),
              Q.degree(),Q.count_roots(-sp.oo,sp.oo),flush=True)
        raise SystemExit

def run(s,deadline):
    T = Pullback(s)
    if s==0:
        assert T.actual((2,3,3,1,4))==(1,3359,68050,50024)
    W = T.terminal()
    ntest = 3*T.K+2
    Z = T.pull(0,T.R,W,True)
    blocks = Z.reshape((3*T.K+1,-1,4))
    assert np.array_equal(sum(comb(ntest,j)*v for j,v in enumerate(blocks)),
                          T.pull(0,T.R+2*ntest,W))
    front = [((),W)]
    closed,empty,tailissues,pairs = 0,0,[],Counter()
    for depth in range(1,41):
        nxt = []
        for idx,(suffix,W) in enumerate(front):
            if time.monotonic()>deadline:
                print("TIME",s,"depth",depth,"parents processed",idx,"of",len(front),
                      "children still open",len(nxt),"closed",closed,"empty",empty,
                      "tail issues",tailissues[:5],"witness pairs",len(pairs),flush=True)
                return
            m = sum(suffix)
            for r in range(1,T.R+2):
                tail = r>=T.R
                Z = T.pull(m,r,W,tail)
                ab = separate(Z,T.witness)
                if ab is not None:
                    closed += 1
                    pairs[ab] += 1
                    continue
                parts = (r,)+suffix
                if tail:
                    tailissues.append(parts)
                    if len(tailissues)<=3: print("OPEN TAIL",s,parts,flush=True)
                    continue
                n = len(T.layout(T.cap(m+r)))
                if len(Z)>n:
                    check_actual(parts,tuple(map(int,Z[n])))
                    empty += 1
                nxt.append((parts,Z[:n].copy()))
        print("level",s,depth,"open",len(nxt),"closed cumulative",closed,
              "empty checks",empty,"tail issues",len(tailissues),
              "witness pairs",len(pairs),"seconds",round(time.monotonic()-start,1),
              "sample",[z[0] for z in nxt[:2]],flush=True)
        if not nxt:
            print("FINISH",s,"tail issues",tailissues[:20],
                  "most used pairs",pairs.most_common(10),flush=True)
            return
        front = nxt

run(0,start+177)
run(1,start+268)
```
