```python
import math
from collections import Counter
from fractions import Fraction
from itertools import permutations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import sympy as sp

# Tighten the previous orientation-free bound: each nonzero dual vector can
# be used by at most one switch. Keep all three normal-vector types of a line.
root = (11, 7, 8, 255, 255, 255, 1, 3)

def children(s):
    d,k,a,I,J,L,e,m = s
    reps,active,left,tables = {0:0},0,0,[]
    for right,image in ((k,I),(a,J),(d,L)):
        pos = left
        for z in range(1,8):
            if image>>z&1 and z not in reps:
                reps.update({y^z:w^(1<<pos) for y,w in reps.items()})
                active |= 1<<pos
                pos += 1
        assert pos <= right and sum(1<<y for y in reps)==image
        if len(tables)==1 and e: assert pos < right
        if len(tables)==2: assert pos+m <= right
        tables.append([image if not h or h&~active else
                       sum(1<<y for y,w in reps.items() if not (w&h).bit_count()%2)
                       for h in range(1<<right)])
        left = right
    out = Counter()
    for h in range(1,1<<d):
        j,l = h% (1<<k),h% (1<<a)
        out[(d-1,k-bool(j),a-bool(l),tables[0][j],tables[1][l],tables[2][h],
             int(bool(e) and not (h>>(a-1)&1)),m-(h>>(d-m)).bit_count())] += 1
    return out

states,cover = {11:[root]},{}
for d in range(11,0,-1):
    rows = list(map(children,states[d]))
    states[d-1] = sorted(set().union(*(row.keys() for row in rows)))
    idx = {s:i for i,s in enumerate(states[d-1])}
    ijv = [(i,idx[s],n) for i,row in enumerate(rows) for s,n in row.items()]
    ii,jj,vv = zip(*ijv)
    cover[d] = csr_matrix((np.array(vv,dtype=np.int64),(ii,jj)),
                          shape=(len(rows),len(idx)))

def pack(k,a,I,J,L,e,m):
    return ((((((k*9+a)*256+I)*256+J)*256+L)*2+e)*4+m)

normal_ann = np.array([sum(1<<q for q in range(8) if not (q&w).bit_count()%2)
                       if w<8 else 255 for w in range(2048)])
pop = np.array([w.bit_count() for w in range(2048)])
def intersection_type(h,g,d):
    dims,imgs = [],[]
    for n in (7,8,11):
        u,v = h% (1<<n),g% (1<<n)
        dims.append(n-(u!=0).astype(int)-((v!=0)&(u!=v)).astype(int))
        imgs.append(normal_ann[u]&normal_ann[v]&normal_ann[u^v])
    assert np.all(dims[2]==d)
    keys = np.array([pack(*s[1:]) for s in states[d]])
    order = np.argsort(keys)
    w = pack(dims[0],dims[1],*imgs,((h|g)&128)==0,3-pop[(h|g)>>8])
    out = order[np.searchsorted(keys[order],w)]
    assert np.array_equal(keys[out],w)
    return out

normals = np.arange(1,2048)
pt = np.r_[0,intersection_type(normals,np.zeros_like(normals),10)]
ptcap = np.bincount(pt[1:],minlength=len(states[10]))
H,G = [],[]
for u in range(1,2048):
    v = np.arange(u+1,2048)
    v = v[v<(v^u)]
    if len(v):
        H.append(np.full(len(v),u)); G.append(v)
H,G = np.concatenate(H),np.concatenate(G)
lt = intersection_type(H,G,9)
ambient = np.bincount(lt,minlength=len(states[9]))
assert len(lt)==2047*1023//3
assert np.array_equal(3*ambient,(cover[11]@cover[10]).toarray()[0])
P = np.sort(np.column_stack((pt[H],pt[G],pt[H^G])),axis=1)
npt = len(ptcap)
codes,mult = np.unique(((lt*npt+P[:,0])*npt+P[:,1])*npt+P[:,2],return_counts=True)
p2 = codes%npt; codes //= npt
p1 = codes%npt; codes //= npt
p0 = codes%npt; typ = codes//npt
del H,G,P,lt
nclass = len(mult)
M = csr_matrix((np.ones(4*nclass),
                (np.r_[np.zeros(nclass,dtype=int),1+p0,1+p1,1+p2],
                 np.tile(np.arange(nclass),4))),shape=(1+npt,nclass))
assert np.array_equal((M@mult)[1:],ptcap*1023)
print("Normal types, line types, refined line types:",npt,len(ambient),nclass,flush=True)

Btab,Ctab = {},{}
for d,ss in states.items():
    bt,ct = [],[]
    for _,k,a,I,J,L,e,m in ss:
        def fibers(n,img):
            return [(1<<n)//img.bit_count()*(img&z).bit_count() for z in range(256)]
        u,v,w = fibers(k,I),fibers(a,J),fibers(d,L)
        bt.append([v[z]-u[z]+e*(not z&1) for z in range(256)])
        ct.append([w[z]-v[z]+u[z]-(z&1)+m*(not z&1) for z in range(256)])
    Btab[d] = np.array(bt,dtype=np.int16).T.copy()
    Ctab[d] = np.array(ct,dtype=np.int16).T.copy()
sel = [[255^s for s in range(128) if not s&(s<<1) and s.bit_count()==i]
       for i in range(5)]
def gamma(f):
    b = f.astype(object)
    for j in range(8):
        v = b.reshape(len(b),-1,2,1<<j)
        v[:,:,1,:] -= v[:,:,0,:]
    return list(zip(*(b[:,ix].sum(axis=1).tolist() for ix in sel)))
div = {d:np.array([(1<<(d-s.bit_length()))-1 for s in range(1<<min(8,d-1))])
       for d in range(1,12)}

def data(B,C):
    size = {d:Btab[d][B]+Ctab[d][C] for d in range(12)}
    full = {d:size[d]>np.maximum.reduceat(size[d-1][cover[d].indices],
                                          cover[d].indptr[:-1]) for d in range(1,12)}
    if not full[11][0]: return
    f = np.ones((1,1),dtype=np.int64)
    for d in range(1,12):
        f = (cover[d]@f)//div[d]
        if d<=8: f = np.c_[f,f*full[d][:,None]]
        if d==9:
            df = np.zeros_like(f)
            df[:,128:] = (f[:,:128]-f[:,128:])*full[d][:,None]
            delta = gamma(df)
    return gamma(f)[0],delta

maps = []
for a,b,c in permutations(range(1,8),3):
    if a^b==c: continue
    f = [0,a,b,a^b,c,a^c,b^c,a^b^c]
    maps.append([sum(1<<f[i] for i in range(8) if z>>i&1) for z in range(256)])
seen,reps = set(),[]
for B in range(256):
    for C in range(256):
        if (B,C) not in seen:
            orbit = {(f[B],f[C]) for f in maps}
            seen.update(orbit); reps.append((B,C,len(orbit)))
assert len(reps)==1056

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cuts(g):
    roots = np.roots([float(v)/g[4] for v in reversed(g)])
    if any(abs(z.imag)>1e-8 or z.real>=0 for z in roots):
        return None
    r = sorted(float(z.real) for z in roots)
    out = [[None]]
    for x,y,first in zip(r,r[1:],map(Fraction,("-4","-1/2","-1/8"))):
        opts = [first] if x<float(first)<y else []
        for w in (.5,.35,.65,.2,.8):
            z = -math.exp((1-w)*math.log(-x)+w*math.log(-y))
            opts.extend(Fraction(z).limit_denominator(q) for q in (32,512))
        out.append(list(dict.fromkeys(t for t in opts if x<float(t)<y)))
    return out+[[Fraction(0)]]

def exact_dual_bound(loss,K):
    # A numerical LP only proposes point prices. The inequality returned here
    # is rational and valid for ANY nonnegative prices: residual loss on a
    # refined type is charged at its total ambient multiplicity.
    ids = np.array([i for i,j in enumerate(typ) if loss[j]>0],dtype=int)
    if not len(ids): return Fraction(0)
    W = max(loss)
    costs = [loss[typ[i]] for i in ids]
    cap = np.r_[K,ptcap]
    res = linprog([-v/W for v in costs],A_ub=M[:,ids],b_ub=cap,
                  bounds=[(0,int(mult[i])) for i in ids],method="highs")
    assert res.success,res.message
    S = 1<<34
    Y = [W*max(0,math.ceil(-float(m)*S)) for m in res.ineqlin.marginals]
    upper = sum(int(n)*y for n,y in zip(cap,Y))
    for i,v in zip(ids,costs):
        spare = S*v-Y[0]-Y[1+p0[i]]-Y[1+p1[i]]-Y[1+p2[i]]
        if spare>0: upper += int(mult[i])*spare
    return Fraction(upper,S)

def certify(g,delta,opts,K):
    cert = []
    for j,ts in enumerate(opts):
        sign = (-1)**j
        tests = []
        for t in ts:
            coeff = ((0,0,0,0,sign) if t is None else
                     tuple(sign*t.numerator**i*t.denominator**(4-i) for i in range(5)))
            base = dot(g,coeff)
            if base<=0: continue
            loss = [-dot(d,coeff) for d in delta]
            budget,upper = K,0
            for v,n in sorted(zip(loss,ambient),reverse=True):
                if v<=0 or not budget: break
                n = min(budget,int(n)); upper += n*v; budget -= n
            if upper<base:
                cert.append((str(t),Fraction(base-upper,base),"cardinality"))
                break
            tests.append((t,base,loss))
        else:
            for t,base,loss in tests:
                upper = exact_dual_bound(loss,K)
                if upper<base:
                    cert.append((str(t),(base-upper)/base,"point packing"))
                    break
            else:
                return None
    return cert

stats = Counter()
failed = []
packing_examples = []
worst = (Fraction(2),None)
for B,C,wt in reps:
    result = data(B,C)
    if result is None: continue
    g,delta = result
    opts = cuts(g)
    if opts is None:
        t = sp.symbols("t")
        sq = sp.Poly.from_list(list(reversed(g)),gens=t).sqf_part()
        print("BASE",B,C,g,"squarefree degree and negative roots",
              sq.degree(),sq.count_roots(-sp.oo,0),flush=True)
        continue
    stats["full rank reps"]+=1; stats["full rank pairs"]+=wt
    # 682 is floor(2047/3), i.e. no line-count restriction beyond disjointness.
    cert = certify(g,delta,opts,682)
    K = 682 if cert else 341
    if cert is None: cert = certify(g,delta,opts,341)
    if cert is None:
        failed.append((B,C,wt,g)); continue
    stats[f"cap {K} reps"]+=1; stats[f"cap {K} pairs"]+=wt
    if any(row[2]=="point packing" for row in cert):
        stats["reps using point prices"]+=1
        if len(packing_examples)<3:
            packing_examples.append((B,C,K,g,[(t,str(v),m) for t,v,m in cert]))
    margin = min(v for _,v,_ in cert)
    if margin<worst[0]:
        worst = margin,(B,C,K,g,[(t,str(v),m) for t,v,m in cert])
print("Totals:",dict(stats))
print("Unresolved even at 341:",failed)
print("Point-price examples:",packing_examples)
print("Smallest certified signed margin / base:",str(worst[0]),worst[1])
```
