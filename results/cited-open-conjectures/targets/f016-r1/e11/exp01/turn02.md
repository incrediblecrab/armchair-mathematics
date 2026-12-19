```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, gcd
import numpy as np

G = list(product(range(3), repeat=3))
X = range(9)
O = (
    [(3*x+y, 3*x+(y+1)%3) for x,y in product(range(3), repeat=2)],
    [(3*x+y, 3*((x+1)%3)+z) for x,y,z in product(range(3), repeat=3)]
)

# Independent identity calculation: weighted matrix-tree theorem on each
# vertex subset, then partition the vertex set into tree components.
@cache
def tree(parts):
    n, p = sum(parts), len(parts)
    if n == 1:
        return (1,)
    if p == 1:
        return (0,)*(n-1) + (n**(n-2),)
    # Transverse weight = 1; degree in vertical weight is recorded explicitly.
    a = [n**(p-2)]
    for m in parts:
        for _ in range(m-1):
            b = [0]*(len(a)+1)
            for k,t in enumerate(a):
                b[k] += (n-m)*t
                b[k+1] += m*t
            a = b
    return tuple(a)

@cache
def forests(S):
    if not S:
        return {(0,0): 1}
    root, A = S & -S, S
    out = Counter()
    while A:
        if A & root:
            parts = tuple(sorted(z for j in range(3)
                                 if (z := ((A >> (3*j)) & 7).bit_count())))
            h = A.bit_count()-1
            rest = forests(S^A)
            for v,w in enumerate(tree(parts)):
                if w:
                    for (a,b),t in rest.items():
                        out[a+v,b+h-v] += w*t
        A = (A-1)&S
    return dict(out)

def cycles(items, act):
    left, out = set(items), []
    while left:
        u, C = min(left), []
        while u in left:
            left.remove(u)
            C.append(u)
            u = act(u)
        out.append(C)
    return out

def signature(g):
    if g == (0,0,0):
        d = {(v,c,v+c):w for (v,c),w in forests(511).items()}
        assert sum(w for (v,c,f),w in d.items() if f==8) == 9**7
        return (0,9,27,tuple(sorted(d.items())))
    a,b,c = g
    perm = [3*((i//3+a)%3)+(i%3+b*(i//3)+c)%3 for i in X]
    V = cycles(X, lambda i: perm[i])
    fixed, columns = [], []
    for kind,edges in enumerate(O):
        EC = cycles(edges, lambda e: (perm[e[0]],perm[e[1]]))
        fixed.append(sum(len(C)==1 for C in EC))
        for C in EC:
            u = [0]*9
            for i,j in C:
                u[i] -= 1
                u[j] += 1
            col = [(j,u[D[0]]) for j,D in enumerate(V) if u[D[0]]]
            assert all(len({u[i] for i in D})==1 for D in V)
            if col:
                columns.append((col,kind,len(C)==1))
    # Coefficients of the exterior product are all maximal minors in
    # cycle-constant integer coordinates. Their gcd is the saturation index.
    out = Counter()
    def visit(start, wedge, v, c, f):
        out[v,c,f] += gcd(*map(abs,wedge.values()))
        for i in range(start,len(columns)):
            col,kind,single = columns[i]
            p = Counter()
            for mask,w in wedge.items():
                for j,t in col:
                    if not (mask >> j)&1:
                        sign = -1 if (mask >> (j+1)).bit_count()%2 else 1
                        p[mask | (1<<j)] += sign*w*t
            p = {m:x for m,x in p.items() if x}
            if p:
                visit(i+1,p,v+(kind==0),c+(kind==1),f+single)
    visit(0,{0:1},0,0,0)
    return (sum(len(C)==3 for C in V),*fixed,tuple(sorted(out.items())))

groups = defaultdict(list)
for g in G:
    groups[signature(g)].append(g)
sigs = list(groups)
print("independently rebuilt trace types:", [(s[:3],len(groups[s])) for s in sigs])

def geom(p, stride, count):
    if count==1:
        return p
    a = np.zeros(len(p)+stride*(count-1),dtype=object)
    for k in range(count):
        a[k*stride:k*stride+len(p)] += p
    return a

@cache
def base(N,x3,e1,e3):
    p = np.array([1],dtype=object)
    for step,count,times in ((1,N,e1),(3,N,e3),(N,3,x3)):
        for _ in range(times):
            p = geom(p,step,count)
    return p

@cache
def kernel(N,x3,e1,e3,h,f):
    p = base(N,x3,e1,e3)
    for step,count,times in ((1,N,f),(3,N//3,h-f)):
        for _ in range(times):
            p = geom(p,step,count)
    for _ in range(8-2*x3-h):
        a = np.zeros(len(p)+N,dtype=object)
        a[:len(p)] += p
        a[N:] -= p
        p = a
    return np.concatenate((np.zeros(3*h-2*f,dtype=object),p))

def traces(N,i,j,T):
    out = []
    for x3,fv,fc,terms in sigs:
        e1 = i*fv+j*fc
        e3 = (9*i+27*j-e1)//3
        tr = defaultdict(lambda:np.zeros(T+1,dtype=object))
        for (v,c,f),w in terms:
            if i or not v:
                p = kernel(N,x3,e1,e3,v+c,f)
                assert len(p)==T+1
                tr[v,c] += w*p
        out.append(tr)
    return out

weights = Counter(tuple(sum(2 if (a*r+b*s)%3==0 else -1 for a,b,c in groups[sg])
                        for sg in sigs) for r,s in product(range(3),repeat=2))
# Twice the real part for either of the conjugate degree-three characters.
nonlin = tuple(sum(6 if g==(0,0,0) else -3 if g[:2]==(0,0) else 0
                   for g in groups[sg]) for sg in sigs)

for N,i,j in product((3,9),range(3),(1,2)):
    T = (N-1)*(9*i+27*j)+8*N
    ts = traces(N,i,j,T)
    stats = [[0,0,None],[0,0,None]]
    firstneg = None
    for nonlinear,wts,nchars in [(0,w,n) for w,n in weights.items()]+[(1,nonlin,2)]:
        raw = defaultdict(lambda:np.zeros(T+1,dtype=object))
        for w,tr in zip(wts,ts):
            if w:
                for mon,p in tr.items():
                    raw[mon] += w*p
        shifted = defaultdict(lambda:np.zeros(T+1,dtype=object))
        for (v,c),p in raw.items():
            for a in range(v+1):
                for b in range(c+1):
                    shifted[a,b] += comb(v,a)*i**(v-a)*comb(c,b)*j**(c-b)*p
        z = shifted[0,0]
        assert all(x%54==0 for x in z)
        interior = min(z[N+1:T-N+1])//54
        st = stats[nonlinear]
        st[2] = interior if st[2] is None else min(st[2],interior)
        for mon,p in shifted.items():
            st[0] += nchars*np.count_nonzero(p>0)
            st[1] += nchars*np.count_nonzero(p<0)
            if firstneg is None and np.any(p<0):
                k = int(np.flatnonzero(p<0)[0])
                firstneg = (wts,mon,k,p[k])
    print("N,i,j,top; [positive,negative,least interior unit multiplicity]",
          "linear/nonlinear:",(N,i,j,T),stats,firstneg,flush=True)
```
