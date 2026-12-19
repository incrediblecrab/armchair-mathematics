```python
from math import comb
from fractions import Fraction
from random import Random
from time import monotonic
import numpy as np

# Powers: (13,35,57,17,37,18). Heights: (02,24,04,46,06,68).
# A 24-step sends (x,y,z,u,v,w) to (x-1,y,z,u+1,v,w+1).
rng = Random(240468)
cases = [
    (16,3,20,19,7,3), (24,5,21,5,25,4), (2,19,5,24,7,12),
    (32,2,32,28,8,2), (6,14,9,7,27,9), (36,6,40,9,35,4),
    (50,2,54,41,12,2), (64,1,64,3,1,1), (64,1,64,1,3,1),
    (80,2,76,15,54,2), (45,3,48,80,2,3), (45,3,48,2,80,3),
]
pascal = [tuple(comb(n,k) for k in range(n+1)) for n in range(max(map(sum,cases))+1)]
def C(n,k):
    return pascal[n][k] if 0 <= k <= n else 0

def laurent(m,h):
    A,b,c,D,E,F = m
    x,y,z,u,v,w = h
    return (y-z-A,z-x-b-E,x-y+u-v+E,v-z-c,z-u+w-D-E-F,F-v)

def bounds(m,z,v):
    A,b,c,D,E,F = m
    return A+min(z,D+F), c+min(z,b), min(v,c+D+E)

def evaluate(m,y,z,v,x,u,w):
    A,b,c,D,E,F = m
    X,U,W = bounds(m,z,v)
    total = np.zeros(len(x),dtype=object)
    peak = np.zeros(len(x),dtype=object)
    mode = np.full(len(x),-1,dtype=int)
    labels = []

    # For 04 allocation (k,i,j,t) on (35,17,37,18), put l=k+j.
    # alpha = #13 at 24. Conditional on the allocation, the left
    # table only depends on l, the right table only on k and t.
    left = {}
    for l in range(max(0,z-D-F),min(y,z,b+E)+1):
        alpha_weights = [(a,C(A,a)*C(b+E-l,y-l-a))
                         for a in range(max(0,y-b-E),min(A,y-l)+1)]
        left[l] = np.array([
            sum(weight*C(A-a+z-l,xx-a) for a,weight in alpha_weights)
            for xx in range(X+1)],dtype=object)
    for k in range(min(b,z)+1):
        for t in range(min(F,z-k)+1):
            terms = []
            for l in range(max(k,z-t-D),min(k+E,z-t,y)+1):
                if l not in left:
                    continue
                i,j = z-l-t,l-k
                label = len(labels)
                labels.append((k,i,j,t))
                weight = C(b,k)*C(D,i)*C(E,j)*C(F,t)
                terms.append((label,weight*left[l]))
            if not terms:
                continue
            ls = np.zeros(X+1,dtype=object)
            lp = np.zeros(X+1,dtype=object)
            lm = np.full(X+1,-1,dtype=int)
            for label,vec in terms:
                ls += vec
                gt = vec > lp
                lm[vec==lp] = -1
                lm[gt] = label
                np.maximum(lp,vec,out=lp)

            # delta = #unmarked 18 at 06; gamma = #57 at 06.
            # Exactly v-t-delta labeled copies are eligible at 68.
            right = np.zeros((U+1,W+1),dtype=object)
            for delta in range(min(F-t,v-z+k)+1):
                rest = v-z+k-delta
                N = D+E-z+k+t
                gamma_weights = [(g,C(c,g)*C(N,rest-g))
                                 for g in range(max(0,rest-N),min(c,rest)+1)]
                if not gamma_weights:
                    continue
                uv = np.array([
                    sum(weight*C(c-g+k,uu-g) for g,weight in gamma_weights)
                    for uu in range(U+1)],dtype=object)
                wv = np.array([C(F-t,delta)*C(v-t-delta,ww)
                               for ww in range(W+1)],dtype=object)
                right += uv[:,None]*wv
            r = right[u,w]
            total += ls[x]*r
            val = lp[x]*r
            gt = val > peak
            mode[val==peak] = -1
            mode[gt] = lm[x[gt]]
            np.maximum(peak,val,out=peak)
    return total,mode,labels

m0 = (1,2,2,3,1,2)
test,ids,labs = evaluate(m0,3,6,6,np.array([4,3,2]),np.array([1,2,3]),np.array([2,3,4]))
assert list(test)==[8356,20240,5862]
assert (labs[ids[0]],labs[ids[2]])==((1,3,0,2),(2,2,1,1))

def pick(lo,hi):
    return rng.choice((lo,min(lo+1,hi),hi,max(hi-1,lo),rng.randint(lo,hi),
                       rng.randint(lo,hi),rng.randint(lo,hi)))

def run(m,deadline):
    A,b,c,D,E,F = m
    Z = b+D+E+F
    slabs = []
    for z in (Z//2, Z-1, Z//3, 2*Z//3, 1, Z-2, (Z+1)//2, 2, 3*Z//4):
        yl,yh = max(0,z-D-F), A+b+E
        vl,vh = max(0,z-b), c+D+E+F
        for y,v in (((yl+yh)//2,(vl+vh)//2), (pick(yl,yh),pick(vl,vh)),
                    (yh-rng.randrange(min(3,yh-yl+1)),vh-rng.randrange(min(3,vh-vl+1)))):
            if (y,z,v) not in slabs:
                slabs.append((y,z,v))
    counts = [0,0,0]
    best = [None,None,None]
    farthest = 0
    done = 0
    for y,z,v in slabs:
        if monotonic()>deadline:
            break
        X,U,W = bounds(m,z,v)
        lines = set()
        for _ in range(150):
            uu = pick(0,U)
            xx = pick(0,X) if rng.getrandbits(1) else rng.randint(0,X)
            ww = pick(0,W) if rng.getrandbits(1) else rng.randint(0,W)
            lines.add((xx+uu,ww-uu))
        xs,us,ws,centers = [],[],[],[]
        for K,J in sorted(lines):
            a,d = max(0,K-X,-J),min(U,K,W-J)
            if d-a < 2:
                continue
            centers.extend(range(len(xs)+1,len(xs)+d-a))
            for uu in range(a,d+1):
                xs.append(K-uu); us.append(uu); ws.append(J+uu)
        x,u,w = map(np.array,(xs,us,ws))
        if not len(x):
            continue
        T,mode,labels = evaluate(m,y,z,v,x,u,w)
        done += 1
        for ix in centers:
            L,M,R = T[ix-1],T[ix],T[ix+1]
            if not L or not R:
                continue
            il,ir = mode[ix-1],mode[ix+1]
            sl = labels[il] if il>=0 else None
            sr = labels[ir] if ir>=0 else None
            dist = sum(abs(a-bb) for a,bb in zip(sl,sr))//2 if sl and sr else 0
            farthest = max(farthest,dist)
            num,den = M*M,L*R
            for cat in range(1+min(2,dist)):
                counts[cat] += 1
                old = best[cat]
                if old is None or num*old[1]<old[0]*den:
                    h = (xs[ix],y,z,us[ix],v,ws[ix])
                    best[cat] = (num,den,h,laurent(m,h),(L,M,R),sl,sr)
            if num < den:
                print("CANDIDATE for independent Ptolemy verification",m,best[0][2:],flush=True)
                return True
    print("powers",m,"slabs",done,"positive-endpoint triples / switched / moved >=2:",
          counts,"largest # marks reallocated",farthest,flush=True)
    for cat,rec in enumerate(best):
        if rec is not None:
            print(("all","switched","moved>=2")[cat],Fraction(rec[0],rec[1]),
                  "height, Laurent center, triple, endpoint modes:",*rec[2:],flush=True)
    return False

end = monotonic()+265
for m in cases:
    if monotonic()>end or run(m,min(end,monotonic()+20)):
        break
```
