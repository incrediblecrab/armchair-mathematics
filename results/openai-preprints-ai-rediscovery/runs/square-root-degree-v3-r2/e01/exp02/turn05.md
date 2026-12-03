```python
from itertools import product
from collections import defaultdict, Counter
from math import comb, log
from time import monotonic

# Three free bits besides the reserved odd-extension bit. For each
# nonconstant affine layout, take its largest-displacement edge first.
# The other four edge starts must form a parallelogram, so find them by
# a pair-sum join rather than repeatedly scanning all possible deltas.
start = monotonic()
B = 1024
J = B**4
D = [tuple((-1)**(k-i)*comb(k,i) for i in range(k+1)) for k in range(4)]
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
    for a,(A,ma,sa,_) in enumerate(L):
        for b in V[A[5]]:
            F,mb,sb,_ = L[b]
            for e in ((None,) if c==1 else VW.get((A[5],2*F[4]-A[4]),())):
                G,me,se,_ = L[e] if e is not None else (F,0,0,None)
                for d in ((None,) if c<3 else VWX.get((A[5],3*F[4]-2*A[4],3*G[3]-3*F[3]+A[3]),())):
                    T,md,sd,_ = L[d] if d is not None else (G,0,0,None)
                    def level(k):
                        v = A[k]+J*(F[k-1]-A[k-1])
                        if c>=2:
                            v += J**2*(G[k-2]-2*F[k-2]+A[k-2])
                        if c==3:
                            v += J**3*(T[k-3]-3*G[k-3]+3*F[k-3]-A[k-3])
                        return v
                    if c==3:
                        m,s = ma+3*mb+3*me+md, sa+3*sb+3*se+sd+3*(ma+mb-me-md)
                    elif c==2:
                        m,s = ma+2*mb+me, sa+2*sb+se+2*(ma-me)
                    else:
                        m,s = ma+mb,sa+sb+ma-mb
                    H[level(5)][level(4)].append((level(3),s,m,(a,b,e,d)[:c+1]))
    return H

def verify(c,ids):
    n = 10+c
    masks = [[L[i][3] for i in layer] for layer in ids]
    def f(j):
        z=j>>(n-1)
        if z:
            j^=(1<<n)-1
        a=(j&7).bit_count()
        b=((j>>3)&7).bit_count()
        e=((j>>6)&((1<<c)-1)).bit_count()
        free=(j>>(6+c))&7
        return (1-2*z)*(2*((masks[free][e][a]>>b)&1)-1)
    w=[f(j) for j in range(1<<n)]
    for k in range(n):
        for j in range(1<<n):
            if not (j>>k)&1:
                h=j^(1<<k)
                w[j],w[h]=w[j]+w[h],w[j]-w[h]
    M=sum(w[1<<k] for k in range(n))
    deg=max(j.bit_count() for j in range(1<<n) if w[j])
    assert M>0 and M*M>5*4**n and deg<=5 and not w[0]
    print("VERIFIED WIN",c,n,M,deg,masks,flush=True)

def search(c):
    H=inners(c)
    n=10+c
    # By odd-quintic slope integrality the first possible win is 9/4.
    target=9*(1<<(n-2))
    print("inner",c,"tables",sum(len(ls) for g in H.values() for ls in g.values()),
          "tops",len(H),"time",round(monotonic()-start,1),flush=True)
    stats=Counter()
    for groups in H.values():
        ws=sorted(groups)
        caps={w:tuple(max(2*(s+k*m) for _,s,m,_ in g) for k in (4,2,0,-2))
              for w,g in groups.items()}
        if sum(comb(3,j)*max(v[j] for v in caps.values()) for j in range(4))<target:
            continue
        stats["top survives"]+=1
        opts={}
        def examine(nodes):
            js=[i.bit_count() for i in range(8)]
            ub=sum(caps[w][j] for w,j in zip(nodes,js))
            if ub<target:
                return False
            stats["affine survives"]+=1
            slack=ub-target
            os=[]
            for w,j in zip(nodes,js):
                if (w,j) not in opts:
                    losses={}
                    for x,s,m,ids in groups[w]:
                        loss=caps[w][j]-2*(s+(4-2*j)*m)
                        if x not in losses or loss<losses[x][0]:
                            losses[x]=(loss,ids)
                    opts[w,j]=sorted((loss,x,ids) for x,(loss,ids) in losses.items())
                os.append([(loss,x*(-1)**j,ids) for loss,x,ids in opts[w,j] if loss<=slack])
            parts=[[],[]]
            costs=[0.,0.]
            for i in sorted(range(8),key=lambda i:-len(os[i])):
                h=int(costs[1]<costs[0])
                costs[h]+=log(len(os[i]))+0.001
                parts[h].append(i)
            def half(inds,t=0,loss=0,x=0,picks=()):
                if t==len(inds):
                    yield x,loss,picks
                    return
                for l,y,ids in os[inds[t]]:
                    if l+loss>slack:
                        break
                    yield from half(inds,t+1,l+loss,x+y,picks+(ids,))
            left={}
            for count,(x,l,ids) in enumerate(half(parts[0])):
                if count==500000:
                    stats["unresolved joins"]+=1
                    return False
                if x not in left or l<left[x][0]:
                    left[x]=(l,ids)
            for count,(x,l,ids) in enumerate(half(parts[1])):
                if count==500000:
                    stats["unresolved joins"]+=1
                    return False
                if -x in left and left[-x][0]+l<=slack:
                    picked=dict(zip(parts[0]+parts[1],left[-x][1]+ids))
                    verify(c,[picked[j] for j in range(8)])
                    return True
            return False
        for w in ws:
            if examine((w,)*8):
                return True
        edges=defaultdict(list)
        for w in ws:
            for v in ws:
                if w!=v:
                    edges[v-w].append(w)
        for d,starts in edges.items():
            cap={w:tuple(caps[w][j]+caps[w+d][j+1] for j in range(3)) for w in starts}
            mx=[max(t[j] for t in cap.values()) for j in range(3)]
            if mx[0]+2*mx[1]+mx[2]<target:
                continue
            mid=defaultdict(list)
            for i,b in enumerate(starts):
                for f in starts[i:]:
                    s=cap[b][1]+cap[f][1]
                    if mx[0]+s+mx[2]>=target:
                        mid[b+f].append((s,b,f))
            for a in starts:
                for t in starts:
                    for s,b,f in mid.get(a+t,()):
                        if (cap[a][0]+s+cap[t][2]>=target and
                            max((abs(b-a),b-a),(abs(f-a),f-a))<=(abs(d),d)):
                            if examine((a,a+d,b,b+d,f,f+d,t,t+d)):
                                return True
    print("finished",c,"n",n,"target",target,dict(stats),"time",round(monotonic()-start,1),flush=True)
    return False

for c in (3,2,1):
    if search(c):
        break
```
