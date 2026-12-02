```python
from itertools import product, zip_longest
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, factorial
from fractions import Fraction
from time import monotonic

start = monotonic()
E = tuple(256**i for i in range(8))
edges = [(i,j) for i in (0,2,4,6) for j in (i-1,i+1) if 0<=j<8]
def pack(a):
    return sum(x*e for x,e in zip(a,E))
def unpack(k):
    a = []
    for _ in E:
        x = (k+128)%256-128
        a.append(x)
        k = (k-x)//256
    assert k==0
    return tuple(a)

def character(d):
    I = [i for i,x in enumerate(d) if x]
    b = [-x for x in d]
    for i,j in edges:
        b[i] += d[j]
    terms = []
    for bits in product((0,1),repeat=len(I)):
        s = [0]*8
        for i,x in zip(I,bits):
            s[i] = x
        if any(s[i] and d[j] and not s[j] for i,j in edges):
            continue
        a = b.copy()
        for i,j in edges:
            a[i] -= s[j]
            a[j] += s[i]
        terms.append(tuple(a))
    return terms

def mul(a,b):
    c = Counter()
    for u,x in a.items():
        for v,y in b.items():
            c[u+v] += x*y
    return c

d = [tuple(-int(i==j) for j in range(8)) for i in range(8)]
Y = [{e:1} for e in E]
for i in (0,2,4,6,1,3,5,7)*2:
    nei = [j for j in (i-1,i+1) if 0<=j<8]
    D = tuple(max(0,sum(d[j][t] for j in nei))-d[i][t] for t in range(8))
    assert set(D)<={0,1}
    f = Counter(pack(a) for a in character(D))
    rhs = {0:1}
    for j in nei:
        rhs = mul(rhs,Y[j])
    rhs[0] += 1
    assert mul(f,Y[i])==rhs
    Y[i],d[i] = f,D
K = [tuple(Y[i]) for i in (2,3,4,5)]
assert all(all(x==1 for x in Y[i].values()) for i in (2,3,4,5))
print("Verified 16 exchange identities. Factor term counts:",list(map(len,K)),flush=True)

F = [[unpack(k) for k in ks] for ks in K]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
half = list(product((-1,0,1),repeat=4))
left = {w:[[dot(w,a[:4]) for a in f] for f in F] for w in half}
right = {w:[[dot(w,a[4:]) for a in f] for f in F] for w in half}
groups = defaultdict(list)
for a,b in product(half,repeat=2):
    desc = []
    for ks,L,R in zip(K,left[a],right[b]):
        s = tuple(x+y for x,y in zip(L,R))
        z = min(s)
        if s.count(z)!=1:
            break
        desc.append((ks[s.index(z)],tuple(x-z for x in s)))
    else:
        v = sum(k for k,_ in desc)
        groups[v].append((a+b,v,desc))
order = [r for batch in zip_longest(*groups.values()) for r in batch if r is not None]
print("6561 ternary weights; accepted weights / vertices:",len(order),len(groups),flush=True)

def unit():
    return [{0:1},{},{},{},{},{}]
def conv(a,b):
    c = [{} for _ in range(6)]
    for h,A in enumerate(a):
        if A:
            for g in range(6-h):
                B = b[g]
                if B:
                    C = c[h+g]
                    for u,x in A.items():
                        for v,y in B.items():
                            t = u+v
                            C[t] = C.get(t,0)+x*y
    return c

ids = {}
rows,degree,values = [],[],[]
choose = [[comb(m,k) for k in range(6)] for m in range(11)]
def intern(t):
    t = tuple(t)
    z = ids.get(t)
    if z is None:
        z = ids[t] = len(rows)
        rows.append(t)
        degree.append(max((k for k,x in enumerate(t) if x),default=-1))
        values.append(tuple(dot(t,b) for b in choose))
    return z
zero = intern((0,)*6)
def table(desc):
    P = unit()
    for keys,(v,hs) in zip(K,desc):
        f = [{} for _ in range(6)]
        for t,h in zip(keys,hs):
            if h<=5:
                f[h][t-v] = 1
        P = conv(P,f)
    assert P[0]=={0:1}
    P[0] = {}
    power = unit()
    A = {}
    for k in range(6):
        for layer in power:
            for t,x in layer.items():
                if t not in A:
                    A[t] = [0]*6
                A[t][k] = x
        if k<5:
            power = conv(power,P)
    return {t:intern(a) for t,a in A.items()}

def ev(id,m):
    return sum(x*comb(m,k) for k,x in enumerate(rows[id]))
@lru_cache(None)
def cert(l,c,r):
    row = [y*y-x*z for x,y,z in zip(values[l],values[c],values[r])]
    dif = []
    while row:
        dif.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    lead = next((x for x in reversed(dif) if x),0)
    if lead<0:
        m = 1
        while ev(c,m)**2 >= ev(l,m)*ev(r,m):
            m *= 2
        return -1,-1,m,0,0
    for s in range(65):
        if dif[0]<0:
            return int(lead>0),-1,s,0,0
        if min(dif)>=0:
            break
        dif = [x+y for x,y in zip(dif,dif[1:]+[0])]
    else:
        s = -1
    a,b,d = degree[l],degree[c],degree[r]
    if 2*b==a+d:
        return int(lead>0),s,None,rows[c][b]**2*factorial(a)*factorial(d),rows[l][a]*rows[r][d]*factorial(b)**2
    return int(lead>0),s,None,0,0

def run():
    tested,offsets = 0,0
    vertices = set()
    cmpdeg,signs,shifts = Counter(),Counter(),Counter()
    bestn,bestd,example = 0,0,None
    for w,v,desc in order:
        if tested and monotonic()-start>190:
            break
        T = table(desc)
        for u,l in T.items():
            for j,e in enumerate(E,1):
                r = T.get(u+2*e)
                if r is None:
                    continue
                c = T.get(u+e,zero)
                n = 2*degree[c]-degree[l]-degree[r]
                cmpdeg[(n>0)-(n<0)] += 1
                lead,s,m,num,den = cert(min(l,r),c,max(l,r))
                signs[lead] += 1
                shifts[s] += 1
                if m is not None:
                    delta = unpack(u+e)
                    alpha = tuple(m*x+y for x,y in zip(unpack(v),delta))
                    abc = tuple(ev(t,m) for t in (l,c,r))
                    print("WITNESS w,v,delta,j,m,alpha,coeffs,D",w,unpack(v),delta,j,m,alpha,abc,
                          abc[1]**2-abc[0]*abc[2],flush=True)
                    return
                if den and (not bestd or num*bestd<bestn*den):
                    bestn,bestd = num,den
                    example = (w,unpack(v),unpack(u+e),j,tuple(rows[t] for t in (l,c,r)))
        tested += 1
        vertices.add(v)
        offsets += len(T)
    print("tested weights, vertices, offsets, neighbor pairs:",tested,len(vertices),offsets,sum(signs.values()))
    print("degree comparisons, actual D leading signs, certificate shifts (-1 unresolved):",
          dict(cmpdeg),dict(signs),dict(shifts))
    print("distinct coefficient rows / triples up to reversal:",len(rows),cert.cache_info().currsize)
    if bestd:
        print("minimum finite limiting ratio; example w,v,delta,j,rows:",Fraction(bestn,bestd),example)
    print("elapsed seconds:",round(monotonic()-start,2),flush=True)
run()
```
