```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import gcd
from operator import add
import numpy as np
import sympy as sp

# Local exponent order: p02,p03,p35,p05,p57,z. Only exterior edges are 1.
a,b,c,d,e,z = X = sp.symbols("a b c d e z")
p04 = (b+d)/c
p13 = (1+b)/a
p14 = (1+p04*p13)/b
p15 = (c+d*p13)/b
p06 = (d+z)/e
p46 = (p04+p06)/d
p16 = (1+p15*p06)/d

def sparse(f):
    out = Counter()
    for term in sp.Add.make_args(sp.expand(f)):
        coeff, mon = term.as_coeff_Mul()
        exp = tuple(int(mon.as_powers_dict().get(x,0)) for x in X)
        assert coeff.is_Integer and coeff > 0 and mon == sp.prod(x**h for x,h in zip(X,exp))
        out[exp] += int(coeff)
    return out

factors = list(map(sparse,(p14,p46,p16)))
def mult(P,F):
    S = Counter()
    for u,h in P.items():
        for v,k in F.items():
            S[tuple(map(add,u,v))] += h*k
    return S

# Each class stores its multiplicity and one actual representative with its offsets and scale.
rights = {}
lefts = {1:{}, 3:{}}
def save(table,key,rep):
    if key in table:
        table[key][0] += 1
    else:
        table[key] = [1,rep]

for powers in permutations((1,2,3)):
    P = {(0,)*6:1}
    for power,F in zip(powers,factors):
        for _ in range(power):
            P = mult(P,F)
    assert sum(P.values()) == 5**powers[0]*4**powers[1]*7**powers[2]
    R = defaultdict(dict)
    L = {j:defaultdict(dict) for j in lefts}
    for exp,h in P.items():
        w,t = exp[:5],exp[5]
        R[w][t] = h
        for j in L:
            L[j][w[:j]+w[j+1:]][t,w[j]] = h
    for fixed,S in R.items():
        t0 = min(S)
        g = gcd(*S.values())
        key = tuple(S.get(t,0)//g for t in range(t0,max(S)+1))
        save(rights,key,(powers,fixed,t0,g))
    for j in L:
        for fixed,S in L[j].items():
            ts,qs = zip(*S)
            t0,q0 = min(ts),min(qs)
            g = gcd(*S.values())
            key = tuple(tuple(S.get((t,q),0)//g for q in range(q0,max(qs)+1))
                        for t in range(t0,max(ts)+1))
            save(lefts[j],key,(powers,fixed,t0,q0,g))

print("right profiles (raw, reduced):",sum(v[0] for v in rights.values()),len(rights),
      "all gapless and LC:",all(min(s)>0 and all(y*y>=x*w for x,y,w in zip(s,s[1:],s[2:])) for s in rights))
print("left tables (raw, reduced):",{j:(sum(v[0] for v in T.values()),len(T)) for j,T in lefts.items()},flush=True)
groups = defaultdict(list)
for s in rights:
    groups[len(s)].append(s)
groups = [(np.array(ss,dtype=np.int64),np.array([rights[s][0] for s in ss],dtype=np.int64),
           [rights[s][1] for s in ss]) for ss in groups.values()]

def exact_max(n,h,ok):
    # Floating point only proposes an index; integer arithmetic certifies the maximum.
    if not ok.any():
        return None
    v = np.divide(n,h,out=np.zeros(n.shape),where=ok)
    ix = np.unravel_index(v.argmax(),v.shape)
    f = Fraction(int(n[ix]),int(h[ix]))
    nn,hh = n[ok],h[ok]
    if max(int(nn.max())*f.denominator,int(hh.max())*f.numerator) >= 2**63:
        nn,hh = nn.astype(object),hh.astype(object)
    if not np.all(nn*f.denominator <= hh*f.numerator):
        inds = list(zip(*np.nonzero(ok)))
        ix = max(inds,key=lambda i:Fraction(int(n[i]),int(h[i])))
        f = Fraction(int(n[ix]),int(h[ix]))
    return ix,f

for j,tables in lefts.items():
    totals = Counter()
    best = {}
    failures = {}
    for key,(lm,lrep) in tables.items():
        M = np.array(key,dtype=np.int64)
        nt,nq = M.shape
        active = M.any(axis=1)
        lo = M.argmax(axis=1)
        hi = nq-1-M[:,::-1].argmax(axis=1)
        for R,rm,rreps in groups:
            nr,nu = R.shape
            C = np.zeros((nr,nt+nu-1,nq),dtype=np.int64)
            splits = np.zeros(C.shape,dtype=np.int8)
            maxlo = np.full(C.shape[:2],-1)
            minhi = np.full(C.shape[:2],nq)
            for u in range(nu):
                sl = slice(u,u+nt)
                C[:,sl,:] += R[:,u,None,None]*M
                take = (R[:,u,None]>0)&active
                splits[:,sl,:] += take[:,:,None] & (M>0)
                maxlo[:,sl] = np.maximum(maxlo[:,sl],np.where(take,lo,-1))
                minhi[:,sl] = np.minimum(minhi[:,sl],np.where(take,hi,nq))
            def tally(name,mask):
                totals[name] += lm*int(rm @ mask.reshape(nr,-1).sum(axis=1))
            def witness(i,k):
                lp,lf,lt,lq,lg = lrep
                rp,rf,rt,rg = rreps[i]
                summands = [(lt+t,tuple(int(x)*lg*rg*int(R[i,k-t]) for x in M[t]))
                            for t in range(nt) if 0<=k-t<nu and R[i,k-t] and active[t]]
                return dict(left=(lp,lf),right=(rp,rf),K=lt+rt+k,q_start=lq,
                            row=tuple(int(x)*lg*rg for x in C[i,k]),by_left_t=summands)
            occ = C>0
            tally("nonempty slices",occ.any(axis=2))
            tally("nonsingleton slices",occ.sum(axis=2)>=2)
            distinct = maxlo>minhi
            tally("slices mixing seam rows with no common modal interval",distinct)
            gaps = (np.maximum.accumulate(occ,axis=2) & np.maximum.accumulate(occ[:,:,::-1],axis=2)[:,:,::-1] & ~occ).any(axis=2)
            delta = np.diff(C,axis=2)
            valley = (np.maximum.accumulate(delta<0,axis=2) & (delta>0)).any(axis=2)
            for name,mask in (("gapped slices",gaps),("nonunimodal slices",valley)):
                tally(name,mask)
                if name not in failures and mask.any():
                    failures[name] = witness(*map(int,np.argwhere(mask)[0]))
            if nq<3:
                continue
            A,B,D = C[:,:,:-2],C[:,:,1:-1],C[:,:,2:]
            # Even the unnormalized coefficients are <= 34300^2, so the squares fit int64.
            n,h = A*D,B*B
            bad = n>h
            tally("LC failures",bad)
            if "LC" not in failures and bad.any():
                i,k,q = map(int,np.argwhere(bad)[0])
                failures["LC"] = (lrep[3]+q+1,witness(i,k))
            pos = (n>0)&(h>0)
            tally("positive triples",pos)
            tally("positive equalities",pos & (n==h))
            mixed = pos & distinct[:,:,None] & (splits[:,:,:-2]>=2) & (splits[:,:,1:-1]>=2) & (splits[:,:,2:]>=2)
            tally("positive triples mixed at all three entries with differing modes",mixed)
            for name,mask in (("all",pos),("mixed",mixed)):
                result = exact_max(n,h,mask)
                if result and (name not in best or result[1]>best[name][0]):
                    (i,k,q),f = result
                    best[name] = (f,int(lrep[3]+q+1),witness(int(i),int(k)))
    print("direction",("p03" if j==1 else "p05"),dict(totals))
    print("failures",failures,"max LR/C^2 (ratio, center q, witness)",best,flush=True)
```
