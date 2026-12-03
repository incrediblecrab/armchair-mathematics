```python
from itertools import product
from collections import defaultdict, Counter
from math import comb, isqrt

# Refine a third triple to (2,1), and also allow extra singleton blocks.
# Reserve z for the odd extension. The other free bits have no symmetry.
B = 1024
J = B**4
D = [[(-1)**(k-i)*comb(k,i) for i in range(k+1)] for k in range(4)]
def df(v,k):
    return sum(a*b for a,b in zip(D[k],v))
rows = [(r,tuple(df(r,k) for k in range(4))) for r in product((0,1),repeat=4)]
L = []
for rr in product(rows,repeat=4):
    u = {(p,q):df([s[1][q] for s in rr],p) for p,q in product(range(4),repeat=2)}
    if u[3,3]:
        continue
    levels = tuple(sum(x*B**p for (p,q),x in u.items() if p+q==k) for k in range(6))
    v = [comb(3,b)*comb(3,d)*(2*rr[b][0][d]-1) for b,d in product(range(4),repeat=2)]
    score = sum(t*(6-2*(i//4+i%4)) for i,t in enumerate(v))
    masks = tuple(sum(x<<d for d,x in enumerate(row)) for row,_ in rr)
    L.append((levels,sum(v),score,masks))
V,VW,VWX = defaultdict(list),defaultdict(list),defaultdict(list)
for i,(l,*_) in enumerate(L):
    V[l[5]].append(i)
    VW[l[5],l[4]].append(i)
    VWX[l[5],l[4],l[3]].append(i)

def inners(c):
    H = defaultdict(lambda:defaultdict(list))
    for a,(A,*_) in enumerate(L):
        for b in V[A[5]]:
            F = L[b][0]
            for e in VW.get((A[5],2*F[4]-A[4]),()):
                G = L[e][0]
                ds = (None,) if c==2 else VWX.get((A[5],3*F[4]-2*A[4],3*G[3]-3*F[3]+A[3]),())
                for d in ds:
                    ids = (a,b,e) if c==2 else (a,b,e,d)
                    def layer(k):
                        return sum(J**h*df([L[i][0][k-h] for i in ids],h) for h in range(c+1))
                    mass = sum(comb(c,j)*L[i][1] for j,i in enumerate(ids))
                    score = sum(comb(c,j)*(L[i][2]+(c-2*j)*L[i][1]) for j,i in enumerate(ids))
                    H[layer(5)][layer(4)].append((layer(3),score,mass,ids))
    return H

def search(c):
    H = inners(c)
    print("inner",c,"tables",sum(len(ls) for g in H.values() for ls in g.values()),
          "largest affine alphabet",max(map(len,H.values())),flush=True)
    tested, viable, skipped = Counter(),Counter(),Counter()
    best, exactwin = Counter(),Counter()
    witness = {}
    rs = (3,4)
    threshold = {r:isqrt(5*4**(7+c+r))+1 for r in rs}
    for groups in H.values():
        ws = sorted(groups)
        caps = {w:{k:max(2*(s+k*m) for _,s,m,_ in ls) for k in range(-3,6)}
                for w,ls in groups.items()}
        cache = {}
        def options(w,k):
            if (w,k) not in cache:
                a = {}
                for x,s,m,ids in groups[w]:
                    v = 2*(s+k*m)
                    if x not in a or v>a[x][0]:
                        a[x]=(v,ids)
                cache[w,k] = sorted(((v,x,ids) for x,(v,ids) in a.items()),reverse=True)
            return cache[w,k]
        def examine(nodes,r):
            tested[r]+=1
            ks = [r+1-2*i.bit_count() for i in range(1<<r)]
            vs = [caps[w][k] for w,k in zip(nodes,ks)]
            ub = sum(vs)
            best[r] = max(best[r],ub)
            if ub<threshold[r]:
                return
            viable[r]+=1
            if r!=3:
                return
            # At r=3 only one further equation is missing: the alternating
            # sum of the eight degree-3 levels is zero. Keep the best score
            # for each such level at each vertex; levels <=2 are unrestricted.
            slack = ub-max(threshold[r],exactwin[r]+1)
            if slack<0:
                return
            os = [[(vi-v,x,ids) for v,x,ids in options(w,k) if vi-v<=slack]
                  for w,k,vi in zip(nodes,ks,vs)]
            # Split the signed equation into two equally expensive joins.
            parts = [[],[]]
            costs = [1,1]
            for i in sorted(range(8),key=lambda i:-len(os[i])):
                h = 0 if costs[0]<=costs[1] else 1
                parts[h].append(i)
                costs[h]*=len(os[i])
            if max(costs)>300000:
                skipped[r]+=1
                return
            def half(indices):
                for picks in product(*(os[i] for i in indices)):
                    loss = sum(a[0] for a in picks)
                    if loss<=slack:
                        key=sum((-1 if i.bit_count()%2 else 1)*a[1] for i,a in zip(indices,picks))
                        yield key,loss,tuple(a[2] for a in picks)
            left={}
            for key,loss,ids in half(parts[0]):
                if key not in left or loss<left[key][0]:
                    left[key]=(loss,ids)
            for key,loss,ids in half(parts[1]):
                if -key not in left:
                    continue
                l,first=left[-key]
                if l+loss<=slack and ub-l-loss>exactwin[r]:
                    exactwin[r]=ub-l-loss
                    result=dict(zip(parts[0]+parts[1],first+ids))
                    witness[r]=[[L[i][3] for i in result[j]] for j in range(8)]
                    print("WIN",c,r,exactwin[r],witness[r],flush=True)

        # Write the degree-4 level as w0 + sum(delta_i * bit_i).
        # WLOG sort the deltas by permuting singleton coordinates.
        for w0 in ws:
            deltas = [w-w0 for w in ws]
            def grow(nodes,start,r):
                if r in rs:
                    examine(nodes,r)
                if r==max(rs):
                    return
                for j in range(start,len(deltas)):
                    d=deltas[j]
                    if nodes[-1]+d not in groups:
                        continue
                    new=tuple(x+d for x in nodes)
                    if all(x in groups for x in new):
                        grow(nodes+new,j,r+1)
            grow((w0,),0,0)
    for r in rs:
        n=7+c+r
        print("blocks", (3,3,c)+(1,)*(r+1), "n",n,"affine layouts",tested[r],
              "relaxed max M",best[r],"denominator",2**n,"layouts above sqrt(5)",viable[r],
              "r=3 omitted joins",skipped[r],"winning M found",exactwin[r],flush=True)
search(2)
search(3)
```
