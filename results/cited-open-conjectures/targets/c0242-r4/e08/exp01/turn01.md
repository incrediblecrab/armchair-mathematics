```python
from tempfile import NamedTemporaryFile
from time import monotonic

source = r'''
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, lcm, prod
from time import monotonic

class Limit(Exception):
    pass

def reduce_row(x, H, start=0):
    for i in range(start, len(H)):
        h = H[i]
        q = x[i] // h[i]
        if q:
            x = tuple(a-q*b for a,b in zip(x,h))
    return x

def bezout(a,b):
    if a % b == 0:
        return b,0,1
    u,v,s,t = 1,0,0,1
    while b:
        q,r = divmod(a,b)
        a,b,u,s,v,t = b,r,s,u-q*s,t,v-q*t
    return a,u,v

def insert(H,x):
    B = list(H)
    changed = False
    for i,h in enumerate(B):
        d = h[i]
        q,r = divmod(x[i],d)
        if q:
            x = tuple(a-q*b for a,b in zip(x,h))
        if r:
            g,u,v = bezout(d,r)
            B[i] = reduce_row(tuple(u*a+v*b for a,b in zip(h,x)),B,i+1)
            x = reduce_row(tuple((d//g)*b-(r//g)*a for a,b in zip(h,x)),B,i+1)
            changed = True
    if any(x):
        i = len(B)
        assert i < 4 and x[i]
        B.append(x if x[i]>0 else tuple(-a for a in x))
        changed = True
    if not changed:
        return H
    for i in reversed(range(len(B)-1)):
        B[i] = reduce_row(B[i],B,i+1)
    return tuple(B)

def quotient(H,K,nterms):
    # For x in H, the fractional parts of x K^{-1} identify its coset modulo K.
    forms = []
    offset = 0
    for j in range(4):
        c = [Fraction(0)]*4
        for i in reversed(range(j+1)):
            c[i] = (Fraction(i==j)-sum(K[i][h]*c[h] for h in range(i+1,j+1)))/K[i][i]
        den = lcm(*(v.denominator for v in c))
        u = tuple(int(v*den) for v in c)
        g = gcd(den, *(sum(a*b for a,b in zip(u,h)) for h in H))
        mod = den//g
        if mod > 1:
            width = (nterms*mod).bit_length()
            forms.append((u,g,mod,offset,(1<<width)-1))
            offset += width
    def encode(x,sign):
        return sum(((sign*sum(a*b for a,b in zip(x,u))//g)%m)<<s
                   for u,g,m,s,_ in forms)
    if len(forms)==1:
        m = forms[0][2]
        return encode, lambda z: z%m
    params = [(m,s,mask) for _,_,m,s,mask in forms]
    def canonical(z):
        return sum(((((z>>s)&mask)%m)<<s) for m,s,mask in params)
    return encode,canonical

def moments(n,mask):
    return tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j
                     for k in range(n+1) if mask>>k&1) for j in range(4))

def search(n,deadline,cap=180000):
    V = []
    c = 1
    for k in range(n+1):
        w = -c if k&1 else c
        V.append((w,w*k,w*k*k,w*k**3))
        c = c*(n-k)//(k+1)
    z = n//2+1
    bases = [()]*(z+1)
    index = [0]*(z+1)
    for a in reversed(range(z)):
        H = insert(bases[a+1],V[a])
        if n-a != a:
            H = insert(H,V[n-a])
        bases[a] = H
        if len(H)==4:
            index[a] = prod(h[i] for i,h in enumerate(H))
            if n<=14:
                g = 0
                for ks in combinations(range(a,n-a+1),4):
                    g = gcd(g, prod(V[k][0] for k in ks) *
                               prod(y-x for x,y in combinations(ks,2)))
                assert index[a]==g
                assert all(not any(reduce_row(V[k],H)) for k in range(a,n-a+1))
    # Additive, injective packing on all possible signed moment sums in this search.
    shift = n+3*n.bit_length()+4
    half = 1<<(shift-1)
    field = 2*half-1
    P = [sum(v[j]<<(j*shift) for j in range(4)) for v in V]
    def unpack(x):
        out = []
        for j in range(4):
            t = ((x+half)&field)-half
            out.append(t)
            x = (x-t)>>shift
        assert x==0
        return out
    front = [(0,0)]  # exact packed sum, exact support; never merge residue collisions
    a = 0
    peak = 1
    stages = 0
    while a<z:
        if monotonic()>deadline:
            raise Limit((n,a,len(front),"time"))
        if n+1-2*a<=16:
            t = z
        else:
            opts = []
            for t0 in range(a+1,min(a+16,z-1)+1):
                if not index[t0]:
                    break
                gain = (index[t0]//index[a]).bit_length()-1
                bits = 2*(t0-a)-(a==0)
                opts.append((gain-bits,gain,t0))
                if gain>=bits+3:
                    break
            if not opts:
                t=z
            else:
                t = max(opts)[2] if any(g for _,g,_ in opts) else opts[-1][2]
        ids = ([k for k in range(a,n-a+1) if k] if t==z else
               [k for k in range(a,t) if k]+list(range(n-t+1,n-a+1)))
        if t==z:
            canon = lambda x:x
            key = lambda k,s:s*P[k]
            oldkey = lambda b:b
        else:
            encode,canon = quotient(bases[a],bases[t],len(ids)+2)
            key = lambda k,s:encode(V[k],s)
            oldkey = lambda b:encode(unpack(b),1) if b else 0
        def halves(seq,s):
            out = [(0,0,0)]
            for k in seq:
                e,p,m = key(k,s),P[k],1<<k
                out += [(b+e,v+p,h|m) for b,v,h in out]
            return out
        nr = min(len(ids),17,(len(ids)+(len(front)-1).bit_length()+1)//2)
        nl = len(ids)-nr
        if nl>18:
            raise Limit((n,a,t,nl,nr,"half size"))
        right = {}
        for e,p,m in halves(ids[nl:],-1):
            right.setdefault(canon(e),[]).append((p,m))
        left = halves(ids[:nl],1)
        new = []
        for it,(b,m0) in enumerate(front):
            if it%128==0 and monotonic()>deadline:
                raise Limit((n,a,t,len(front),"time in join"))
            e0 = oldkey(b)
            for e,p,m in left:
                for q,h in right.get(canon(e0+e),()):
                    new.append((b+p+q,m0|m|h))
                    if len(new)>cap:
                        raise Limit((n,a,t,len(front),len(new),"frontier"))
        assert (0,0) in new
        front = new
        a = t
        stages += 1
        peak = max(peak,len(front))
    hits = []
    for b,h in front:
        assert b==0 and not h&1
        if h:
            M = moments(n,h)
            assert M==(0,0,0,0)
            hits.append(([k for k in range(n+1) if h>>k&1],M))
    return hits,peak,stages
'''
with NamedTemporaryFile(mode="w", prefix="endpoint_hnf_", suffix=".py", dir=".", delete=False) as f:
    f.write(source)
    print("Reusable search module:", f.name, flush=True)
exec(compile(source, f.name, "exec"))
start = monotonic()
last = 0
peak = (0,0)
stages = 0
try:
    for n in range(1,2049):
        hits,p,s = search(n,start+235)
        if n<=14:
            brute = [m for m in range(2,1<<(n+1),2) if moments(n,m)==(0,0,0,0)]
            assert len(brute)==len(hits)
        last = n
        stages += s
        peak = max(peak,(p,n))
        if hits:
            print("COUNTEREXAMPLE",n,hits[0],flush=True)
            break
        if n%32==0 or n in (15,512,513):
            print("Complete through",n,"nonconstant hits 0; peak (states,n)",peak,
                  "joins",stages,"seconds",round(monotonic()-start,2),flush=True)
except Limit as e:
    print("Incomplete dimension:",e,flush=True)
print("Last complete dimension:",last,"peak:",peak,"joins:",stages,flush=True)
```
