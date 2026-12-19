```python
from itertools import combinations, permutations, groupby
from collections import deque, Counter
from fractions import Fraction
from functools import lru_cache, reduce
from math import prod, lcm, gcd
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

# Regenerate the representatives rather than transcribing sign strings.
start = monotonic()
E = tuple(range(8))
B = list(combinations(E,4))
ix = {b:i for i,b in enumerate(B)}
inc = np.array([[i in b for i in E] for b in B], dtype=np.int16)
def par(s):
    return sum(a>b for i,a in enumerate(s) for b in s[i+1:])%2

terms, offsets, fixed, involved = [], [], [], []
occ = [[] for _ in B]
for S in combinations(E,2):
    for a,b,c,d in combinations(sorted(set(E)-set(S)),4):
        row,sg = [],[]
        for u,v,w,x,h in [(a,b,c,d,0),(a,c,b,d,1),(a,d,b,c,0)]:
            j,k = ix[tuple(sorted(S+(u,v)))],ix[tuple(sorted(S+(w,x)))]
            occ[j].append(3*len(terms)+len(row))
            occ[k].append(3*len(terms)+len(row))
            row.append((j,k))
            sg.append(h^par(S+(u,v))^par(S+(w,x)))
        terms.append(row); offsets.append(sg)
        fixed.append(S); involved.append(S+(a,b,c,d))
terms = np.array(terms,dtype=np.intp)
offsets = np.array(offsets,dtype=np.uint8)
left,right = terms[:,:,0].copy(),terms[:,:,1].copy()
minorocc = np.array([[[k for k in o if i in fixed[k//3] or i not in involved[k//3]]
                      for o in occ] for i in E],dtype=np.intp)
occ = np.array(occ,dtype=np.intp)
def grassmann(x):
    sg = offsets ^ x[left] ^ x[right]
    odd = (sg != sg[:,[1,2,0]]) & (sg != sg[:,[2,0,1]])
    assert odd.any(axis=1).all()
    return odd

permlist = list(permutations(E))
permno = {p:i for i,p in enumerate(permlist)}
seq = np.array(permlist,dtype=np.uint8)[:,np.array(B)]
alt = np.zeros(seq.shape[:2],dtype=np.uint8)
for i,j in combinations(range(4),2):
    alt ^= seq[:,:,i]>seq[:,:,j]
num = np.zeros(256,dtype=np.uint8)
for j,b in enumerate(B): num[sum(1<<i for i in b)] = j
bperm = num[(1<<seq).sum(axis=2)]
del seq
anchors = [ix[(0,1,2,3)]] + [ix[tuple(sorted((set(range(4))-{i})|{4}))] for i in range(4)]
anchors += [ix[(0,1,2,i)] for i in (5,6,7)]
bitw = 1<<np.arange(8)
gauge = np.empty((256,70),dtype=np.uint8)
keys = set()
for i in range(256):
    bits = np.array([(i>>j)&1 for j in E],dtype=np.int16)
    g = ((inc[:,:7]@bits[:7])%2)^bits[7]
    h = int(g[anchors]@bitw)
    keys.add(h); gauge[h] = g
assert len(keys)==256

def canonical(x,odd):
    mutable = ~odd.ravel()[minorocc].any(axis=2)
    d = (mutable*(1-inc.T))@inc
    c = (mutable*inc.T)@inc
    pair = 64*d.astype(np.int32)+c
    edge = (4096*pair+pair.T).tolist()
    color = [tuple(sorted(row)) for row in edge]
    cells = [tuple(g) for k,g in groupby(sorted(E,key=color.__getitem__),key=color.__getitem__)]
    ids = []
    def visit(pre,cc):
        if all(len(g)==1 for g in cc):
            ids.append(permno[pre+tuple(g[0] for g in cc)])
            return
        for v in cc[0]:
            nxt = []
            key = edge[v].__getitem__
            for g in cc:
                if len(g)==1:
                    if g[0]!=v: nxt.append(g)
                else:
                    nxt.extend(tuple(z) for _,z in groupby(sorted((j for j in g if j!=v),key=key),key=key))
            visit(pre+(v,),nxt)
    visit((),cells)
    y = alt[ids] ^ x[bperm[ids]]
    n = y ^ gauge[y[:,anchors]@bitw]
    return min(r.tobytes() for r in n)

rows = np.arange(len(terms))
def obstruction(odd):
    win = np.repeat(terms[rows,odd.argmax(axis=1)],2,axis=0)
    lose = terms[~odd].reshape(-1,2)
    A = csr_matrix((np.tile([1,1,-1,-1],len(win)),
                    (np.repeat(np.arange(len(win)),4),np.column_stack((win,lose)).ravel())),
                   shape=(len(win),70))
    p = linprog(np.zeros(70),A_ub=-A,b_ub=-np.ones(len(win)),bounds=(None,None),method="highs")
    if p.success: return None
    assert p.status==2
    eq = vstack((A.T,csr_matrix(np.ones((1,len(win))))))
    z = linprog(np.ones(len(win)),A_eq=eq,b_eq=np.r_[np.zeros(70),1],
                bounds=(0,None),method="highs")
    assert z.success
    ids = np.flatnonzero(z.x>1e-8)
    q = [Fraction(float(z.x[i])).limit_denominator(10**7) for i in ids]
    L = lcm(*(v.denominator for v in q))
    m = [int(v*L) for v in q]
    g = reduce(gcd,m); m = [v//g for v in m]
    check = [0]*70
    cert = []
    for i,v in zip(ids,m):
        for j in win[i]: check[j]+=v
        for j in lose[i]: check[j]-=v
        cert.append((v,*map(int,win[i]),*map(int,lose[i])))
    assert min(m)>0 and not any(check)
    return cert

first = np.array([c=='-' for c in "-+++----++---+-----++++++------++--+-+-+-+-++-+++-+++---+-+---+++++--+"],dtype=np.uint8)
root = canonical(first,grassmann(first))
pending,seen,bad = deque([root]),{root},[]
while pending:
    s = pending.popleft()
    x = np.frombuffer(s,dtype=np.uint8)
    odd = grassmann(x)
    cert = obstruction(odd)
    if cert is not None:
        bad.append((''.join('-' if u else '+' for u in x),cert))
    for i in np.flatnonzero(~odd.ravel()[occ].any(axis=1)):
        y = x.copy(); y[i] ^= 1
        key = canonical(y,grassmann(y))
        if key not in seen:
            seen.add(key); pending.append(key)
assert (len(seen),len(bad))==(2628,24)
print("Reconstructed",len(seen),"classes;",len(bad),"exact nonrealizability certificates.",flush=True)
shortword,shortcert = min(bad,key=lambda item:len(item[1]))
print("Shortest certificate: seed",shortword,"(multiplicity, larger pair, smaller pair)",shortcert,flush=True)

finite,ground = tuple(range(10)),tuple(range(11))
cls = (0,1,2,3,4,5,6,7,0,1)
def ordered(tab,s):
    return 0 if len(set(s))<len(s) else (-1)**par(s)*tab[tuple(sorted(s))]
def dual(tab,G,r):
    out = {}
    for a in combinations(G,len(G)-r):
        c = tuple(i for i in G if i not in a)
        out[a] = (-1)**par(a+c)*tab[c]
    return out
def chambers(word):
    seed = dict(zip(B,(1 if c=="+" else -1 for c in word)))
    N = {a:ordered(seed,tuple(cls[i] for i in a)) for a in combinations(finite,4)}
    D = dual(N,finite,4)
    ext = D.copy()
    for a in combinations(finite,5):
        ext[a+(10,)] = next((v for i in finite if (v:=ordered(D,a+(i,)))),0)
    M = dual(ext,ground,6)
    coc = set()
    for a in combinations(ground,4):
        v = [ordered(M,a+(i,)) for i in ground]
        supp = sum(1<<i for i in ground if v[i])
        if supp:
            neg = sum(1<<i for i in ground if v[i]<0)
            coc.update(((supp,neg),(supp,supp^neg)))
    F,U = [],[]
    for p in range(1024):
        cover,at_inf = 0,False
        for supp,neg in coc:
            if (p & supp)==neg:
                cover |= supp
                at_inf |= not (supp & 1024)
        if cover==2047:
            F.append(p)
            if at_inf: U.append(p)
    assert (len(F),len(U))==(313,228)
    return [[tuple(p>>2 for p in X if (p&3)==s) for X in (F,U)] for s in range(4)]

bits = tuple(1<<i for i in range(8))
subs = [[j for j in range(256) if j&m==j] for m in range(256)]
def peel(P):
    H = set(P)
    ex = [0]*8
    while H:
        before = len(H)
        for p in sorted(H):
            I = sum(h for h in bits if p^h in H)
            if len(subs[I])>len(H) or not all(p^j in H for j in subs[I]):
                continue
            if any(q!=p and ((p^q)&I)==0 for q in H):
                continue
            # This row operation leaves only the diagonal entry:
            # row(p) <- sum_{J subset I} (-b)_J row(p xor J).
            H.remove(p)
            for i,h in enumerate(bits):
                ex[i] += bool(I&h)
        if before==len(H): break
    core = min((tuple(sorted(q^p for q in H)) for p in H),default=())
    return core,tuple(ex)

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None
def bareiss(a):
    if not a: return 1
    if fmpz_mat is not None: return int(fmpz_mat(a).det())
    old = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        assert pivot>0
        for i in range(k+1,len(a)):
            row = a[i]
            x = row[k]
            for j in range(k+1,i+1):
                row[j] = (pivot*row[j]-x*a[j][k])//old
        old = pivot
    return a[-1][-1]

dens = (3,5,7,11,13,17,19,23)
scale = prod(dens)
def weights(t):
    return tuple(Fraction(t if i<6 else 1,d) for i,d in enumerate(dens))
def scaled_table(t):
    nums = (t,)*6+(1,1)
    return tuple(prod(nums[i] if m & h else dens[i] for i,h in enumerate(bits)) for m in range(256))
tables = {t:scaled_table(t) for t in (1,2)}
@lru_cache(None)
def core_det(t,H):
    tab = tables[t]
    return Fraction(bareiss([[tab[p^q] for q in H] for p in H]),scale**len(H))

# Also record whether cancellation leaves just a central rank-two cycle.
def is_six_cycle(H):
    if len(H)!=12: return False
    nbr = {p:[q for q in H if (p^q).bit_count()==1] for p in H}
    if any(len(v)!=2 for v in nbr.values()): return False
    tour = [H[0],nbr[H[0]][0]]
    while True:
        q, = [v for v in nbr[tour[-1]] if v!=tour[-2]]
        if q in tour: break
        tour.append(q)
    if len(tour)!=12 or q!=tour[0]: return False
    walk = [p^q for p,q in zip(tour,tour[1:]+tour[:1])]
    return set(walk[:6])==set(bits[:6]) and walk[:6]==walk[6:]

expected = {t:(1-prod(weights(t)[:6])**2)**4 for t in (1,2)}
print("Exact normalized targets:",{t:str(v) for t,v in expected.items()},flush=True)
nmatch = nsymbolic = 0
for k,(word,_) in enumerate(bad,1):
    blocks = chambers(word)
    reduced = [[peel(P) for P in pair] for pair in blocks]
    residual = Counter()
    powers = [44]*6+[30]*2
    for pair in reduced:
        for sign,(H,ex) in zip((-1,1),pair):
            if H: residual[H]+=sign
            for i,e in enumerate(ex): powers[i]+=sign*e
    residual = {H:v for H,v in residual.items() if v}
    if all(is_six_cycle(H) for H in residual) and sum(residual.values())==1:
        nsymbolic += powers==[-2]*6+[0,0]
    diffs = []
    for t in (1,2):
        f = tuple(1-b*b for b in weights(t))
        dets = [[core_det(t,H)*prod(x**e for x,e in zip(f,ex)) for H,ex in pair] for pair in reduced]
        assert all(v>0 for pair in dets for v in pair)
        value = prod(u/a for a,u in dets)*prod(x**e for x,e in zip(f,(44,)*6+(30,30)))
        diffs.append(value-expected[t])
        if diffs[-1]:
            print("DISCREPANCY: seed, t, (det F, det U) pairs, normalized =",word,t,dets,value,flush=True)
    print("class",k,"block sizes F/U",[(len(a),len(u)) for a,u in blocks],
          "noncancelling core sizes/multiplicities",[(len(H),v) for H,v in residual.items()],
          "exact differences",*(str(x) for x in diffs),flush=True)
    if any(diffs): break
    nmatch+=1
print("Matched both weights:",nmatch,"of",len(bad),
      "; symbolic reduction to one labeled six-direction cycle:",nsymbolic,
      "; seconds:",round(monotonic()-start,1))
```
