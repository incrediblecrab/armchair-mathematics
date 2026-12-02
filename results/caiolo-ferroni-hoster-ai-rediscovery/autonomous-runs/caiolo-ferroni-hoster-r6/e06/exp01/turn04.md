```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import prod
import sympy as sp

def mask(points):
    return sum(1 << p for p in points)

@cache
def rank(m):
    basis = {}
    while m:
        z = m & -m
        m ^= z
        p = z.bit_length()-1
        while p and p.bit_length() in basis:
            p ^= basis[p.bit_length()]
        if p:
            basis[p.bit_length()] = p
    return len(basis)

@cache
def gaussian(h,i):
    if i == 0 or i == h:
        return 1
    return gaussian(h-1,i-1) + (gaussian(h-1,i) << i)

# Independent count in successively larger ambient projection spaces:
# subtract labelings that are linear on T, then subtract proper spans.
labeled = []
for n in range(5):
    p = (1<<n)-1
    total = sum(((1<<t.bit_count())-(1<<rank(t<<1))) *
                ((1<<(p-t.bit_count()))-1) for t in range(1<<p))
    labeled.append(total-sum(gaussian(n,j)*v for j,v in enumerate(labeled)))
print("labeled genuinely inconsistent spanning triples, by ambient dimension:", labeled)
assert labeled[4] == 871637328

@cache
def subspace_lattice(n):
    level = {0:(0,)}
    spaces = {}
    for w in range(n+1):
        spaces.update(dict.fromkeys(level,w))
        if w==n:
            break
        nxt = {}
        for u,im in level.items():
            for z in range(1,1<<n):
                if u & (1<<z):
                    continue
                ext = tuple(x^z for x in im)
                uu = u | mask(ext)
                if uu not in nxt:
                    nxt[uu] = im+ext
        level = nxt
    return spaces, {u:tuple(v for v in spaces if v&~u==0) for u in spaces}

def flag_gamma(n,h,full,thin):
    dim,sub = subspace_lattice(n)
    top = max(dim,key=dim.get)
    signatures = {}
    types = []
    @cache
    def profile(W,b):
        transitions = Counter()
        for U in sub[W]:
            a = full&U
            if rank(a|(b&U)) != dim[U]:
                continue
            # Enumerate the ACTUAL kernel C of U -> A/I. The induced
            # injection U/C -> A/I is counted separately below.
            for C in sub[U]:
                surv = b&C
                if rank(a|surv) != dim[U]:
                    continue
                ch = -1 if (U,surv)==(W,b) else profile(U,surv)
                transitions[ch,dim[U]-dim[C]] += 1
        sig = (dim[W],bool(full&W),tuple(sorted(transitions.items())))
        if sig not in signatures:
            signatures[sig] = len(types)
            types.append(sig)
        return signatures[sig]

    top_id = profile(top,thin)
    P = 144  # each flag count <= product(2^j-1, j=1..16) < 2^136
    @cache
    def inj(q,k):
        return 0 if k>q else prod((1<<q)-(1<<j) for j in range(k))

    @cache
    def flags(h,idx):
        w,thick,terms = types[idx]
        assert not h or thick
        r = w+h
        byrank = [0]*r
        for (ch,k),number in terms:
            if ch<0:
                ch = idx
            v,has_full,_ = types[ch]
            for i in range((h if has_full else 0)+1):
                j = v+i
                if not 0<j<r:
                    continue
                m = number*gaussian(h,i)*inj(h-i,k)
                if m:
                    byrank[j] += m*flags(i,ch)
        # A nonempty flag has a unique largest proper flat of rank j.
        return 1+sum(byrank[j] << (P*(1<<(j-1))) for j in range(1,r))

    r = h+n
    size = 1<<(r-1)
    data = memoryview(flags(h,top_id).to_bytes((P//8)*size,"little"))
    beta = [int.from_bytes(data[i:i+P//8],"little") for i in range(0,len(data),P//8)]
    maximal = beta[-1]
    for j in range(r-1):
        step = 1<<j
        for a in range(step,size,2*step):
            for i in range(a,a+step):
                beta[i] -= beta[i-step]
    assert min(beta)>=0
    g = [0]*((r-1)//2+1)
    for s in range(size//2):
        if not s&(s<<1):
            g[s.bit_count()] += beta[(size-1)^s]
    return tuple(g),maximal

s = [4,5,6,7,8,9,10]
t = [1,11,14,15]
parent,max0 = flag_gamma(4,12,mask(s),mask(t))
child,max1 = flag_gamma(5,11,mask(s+[p+16 for p in s]),mask([17,11,14,15]))
expected = (237704492200334742102926411021016000, 8221070670459976137984395427427199159,
            97014341167943072817733357373986865544, 486144245539491309311079687332638579780,
            1072634875294776358548612766395871870680, 990768646357415692112301872152483172009,
            327171199883239825338439172865622227392, 25181625674649261663882246820822548208)
assert child == expected
print("independent flag check, d=12: parent/child maximal flag counts",max0,max1)
print("parent Gamma",parent)
print("child Gamma",child)

x = sp.Symbol("x")
bounds = []
for label,g in (("parent",parent),("child",child)):
    p = sp.Poly.from_list([v*(-1)**i for i,v in enumerate(g)][::-1],x)
    iv = p.intervals(eps=sp.Rational(1,10**20))
    assert len(iv)==p.degree() and all(m==1 and a>0 for (a,b),m in iv)
    intervals = [(a,b) for (a,b),m in iv]
    lo = min(a/d for (c,d),(a,b) in zip(intervals,intervals[1:]))
    hi = min(b/c for (c,d),(a,b) in zip(intervals,intervals[1:]))
    scale = 10**12
    print(label,"min adjacent magnitude ratio lies in [L,U]/10^12:",
          int(sp.floor(scale*lo)),int(sp.ceiling(scale*hi)))
    bounds.append((lo,hi))
    if label=="child":
        separators = []
        for (_,l),(r,_) in zip(intervals,intervals[1:]):
            for den in range(1,10000):
                q = sp.Rational(sp.floor(l*den)+1,den)
                if q<r:
                    separators.append(q)
                    break
        signs = [sp.sign(p.eval(z)) for z in [0]+separators]+[sp.sign(p.LC())]
        assert len(signs)==8 and all(a==-b for a,b in zip(signs,signs[1:]))
        print("child: positive internal nodes for Gamma(-z)",separators,
              "signs including 0 and +infinity",signs)
assert bounds[0][1] < bounds[1][0]
print("The inconsistent offset separates the closest pair slightly more in this case.")
```
