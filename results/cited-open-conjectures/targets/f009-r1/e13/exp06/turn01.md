```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np

I = np.int64
def word(*indices):
    return tuple(int(i in indices) for i in range(5))
words = [word(), word(*range(5))] + [word(i) for i in range(5)]
words += [word(i, (i+j)%5) for j in (1, 2) for i in range(5)]
X = np.array([w+(1,) for w in words], dtype=I)
Xpy = X.tolist()
vid = [0,0,1,1] + list(range(2,17))
Vnames = ["0lo","0hi","1lo","1hi"] + [str(tuple(i for i,b in enumerate(words[j]) if b)) for j in vid[4:]]

@lru_cache(None)
def minor(rows, cols):
    if not rows:
        return 1
    i = rows[-1]
    return sum((-1)**(len(rows)-1+j) * Xpy[i][c] *
               minor(rows[:-1], cols[:j]+cols[j+1:])
               for j,c in enumerate(cols) if Xpy[i][c])
cols = tuple(range(6))
norm = {b: tuple((-1)**j * minor(b,cols[:j]+cols[j+1:]) for j in cols)
        for b in combinations(range(17),5)}
def primitive_rows(a):
    a = a[np.any(a!=0,axis=1)]
    return np.unique(a // np.gcd.reduce(abs(a),axis=1)[:,None],axis=0)
n = np.array(list(norm.values()),dtype=I)
vertical = primitive_rows(np.vstack((n[np.all(n@X.T>=0,axis=1)],-n[np.all(n@X.T<=0,axis=1)])))
bv, adj, det = [], [], []
for b in combinations(range(17),6):
    d = minor(b,cols)
    if d:
        bv.append(b)
        adj.append([tuple((1 if d>0 else -1)*(-1)**i*v for v in norm[b[:i]+b[i+1:]])
                    for i in range(6)])
        det.append(abs(d))
bv, adj, det = map(lambda a: np.array(a,dtype=I),(bv,adj,det))
minor.cache_clear()

@lru_cache(None)
def sloped(lower, h, p, q):
    y = np.array(([-h,0] if lower else [0,h])+[0]*5+[p]*5+[q]*5,dtype=I)
    c = np.einsum("bi,bij->bj",y[bv],adj)
    slack = det[:,None]*y - c@X.T
    ok = np.all(slack>=0 if lower else slack<=0,axis=1)
    a = np.column_stack((-c[ok],det[ok]))
    return primitive_rows(a if lower else -a)

perms = [tuple((a+s*i)%5 for i in range(5)) for s in (1,-1) for a in range(5)]
def act(w,perm):
    return tuple(w[i] for i in perm)
def mask(indices):
    return sum(1<<int(i) for i in indices)
def subtable(perm):
    t = [0]*(1<<len(perm))
    for k in range(1,len(t)):
        bit = k & -k
        t[k] = t[k-bit] | 1<<perm[bit.bit_length()-1]
    return t
action = []
for perm in perms:
    pv = list(range(4))+[words.index(act(words[j],perm))+2 for j in vid[4:]]
    action.append((subtable(pv[:10]),subtable(pv[10:]),mask(i for i,v in enumerate(pv) if i==v)))
full = (1<<19)-1

def audit(H,K,p,q,lo,hi):
    z = [-H,0,0,K]+[0]*5+[p]*5+[q]*5
    V = np.column_stack((X[vid],z))
    A = np.vstack((np.column_stack((vertical,np.zeros(len(vertical),dtype=I))),lo,hi))
    slack = A@V.T
    assert np.min(slack)==0
    facets = [mask(np.flatnonzero(row==0)) for row in slack]
    faces = {full}
    for f in facets:
        faces.update({v for u in faces if (v:=u&f).bit_count()>=3})
    seen, obstructions = set(), []
    norb = 0
    for f in sorted(faces,key=lambda v:(v.bit_count(),v)):
        if f in seen: continue
        norb += 1
        witness = f
        stab = []
        for j,(a,b,fix) in enumerate(action):
            im = a[f&1023] | b[f>>10]
            seen.add(im)
            if im==f:
                witness &= fix
                stab.append(j)
        if not witness:
            obstructions.append((f,tuple(stab)))
    assert seen==faces
    return (len(faces),norb,len(obstructions),obstructions[:1])

grids = []
for m in range(15):
    if m<=6:
        source = product(range(m+1),repeat=5)
    elif m<=9:
        source = ((a,b,c,c,b) for a,b,c in product(range(m+1),repeat=3))
    else:
        source = ((a,)*5 for a in range(m+1))
    seen, points, weights = set(), [], []
    for w in source:
        if w in seen: continue
        rot = int(len(set(w))==1)
        if m<=6:
            orb = {act(w,g) for g in perms}
            seen.update(orb)
            wt = (len(orb),rot,sum(act(v,perms[5])==v for v in orb))
        else:
            wt = (0,rot,int(m<=9))
        points.append(w+(m,))
        weights.append(wt)
    xx, ww = np.array(points,dtype=I), np.array(weights,dtype=I)
    ok = np.all(xx@vertical.T>=0,axis=1)
    grids.append((xx[ok],ww[ok]))

@lru_cache(None)
def bounds(lower,h,p,q):
    a = sloped(lower,h,p,q)
    if lower:
        return [np.max(-((xx@a[:,:6].T)//a[:,6]),axis=1) for xx,_ in grids]
    return [np.min((xx@a[:,:6].T)//(-a[:,6]),axis=1) for xx,_ in grids]

def cycl(q,k):
    a = np.zeros(q*k+1,dtype=I)
    a[::q] = [(-1)**j*comb(k,j) for j in range(k+1)]
    return a
D = [cycl(1,7),np.convolve(cycl(1,2),cycl(5,1)),np.convolve(cycl(1,3),cycl(2,2))]
B = [cycl(1,7),cycl(5,3),cycl(2,5)]
def calculate(H,K,p,q):
    low, high = bounds(True,H,p,q),bounds(False,K,p,q)
    N = np.array([np.maximum(0,u-l+1)@wt for l,u,(_,wt) in zip(low,high,grids)])
    assert tuple(N[0])==(1,1,1)
    traces, polynomial = [], True
    for j in range(3):
        n = len(B[j])-1
        ehrnum = np.convolve(N[:n,j],B[j])[:n]
        phi = np.convolve(N[:7,j],D[j])[:7]
        polynomial &= np.array_equal(np.trim_zeros(np.convolve(ehrnum,D[j]),'b'),
                                     np.trim_zeros(np.convolve(phi,B[j]),'b'))
        traces.append(phi)
    E,R,S = traces
    raw = np.column_stack((E+4*R+5*S,E+4*R-5*S,2*(E-R)))
    assert np.all(raw%10==0)
    mult = raw//10
    F = (N[:4,0]+4*N[:4,1]-5*N[:4,2])//10
    assert mult[2,1]==F[2]-4
    assert mult[3,1]==F[3]-7*F[2]-2*(N[2,2]-N[2,1])+2*N[1,0]-6
    return N[:7].tolist(), np.array(traces).T.tolist(), mult.tolist(), bool(polynomial)

records = {}
for p,q in combinations(range(-2,3),2):
    for H,K in product(range(1,4),repeat=2):
        key = H,K,p,q
        a = audit(*key,sloped(True,H,p,q),sloped(False,K,p,q))
        records[key] = (a,*calculate(*key))
valid = [k for k,v in records.items() if not v[0][2]]
print("bases,vertical facets,tests,valid:",len(bv),len(vertical),len(records),len(valid))
print("valid keys (H,K,p,q):",valid)
for pq in combinations(range(-2,3),2):
    ks = [k for k in records if k[2:]==pq]
    print(pq,"passing",sum(k in valid for k in ks),"bad face orbit range",
          (min(records[k][0][2] for k in ks),max(records[k][0][2] for k in ks)),
          "sign degree 2 / 3 ranges",
          [(min(records[k][3][i][1] for k in ks),max(records[k][3][i][1] for k in ks)) for i in (2,3)])
for name,ks in [("all",list(records)),("valid",valid)]:
    if not ks: continue
    t = np.array([records[k][3] for k in ks])
    print(name,"polynomial",sum(records[k][4] for k in ks),
          "negative in degrees 0:6",sum(np.min(row)<0 for row in t),
          "degree 2:5 multiplicity minima, maxima",t.min(axis=0)[2:6].tolist(),t.max(axis=0)[2:6].tolist())
    for i in (2,3):
        k = min(ks,key=lambda k:records[k][3][i][1])
        print(name,"degree",i,"argmin",k,"(faces,orbits,bad,example), N, traces, multiplicities, polynomial:",records[k])
for pq in combinations(range(-2,3),2):
    k = min((k for k in records if k[2:]==pq),key=lambda k:(records[k][0][2],k))
    bad = records[k][0][3]
    if bad:
        f,stab = bad[0]
        print("sample failed face",k,[Vnames[i] for i in range(19) if f>>i&1],"stabilizer indices",stab)
```
