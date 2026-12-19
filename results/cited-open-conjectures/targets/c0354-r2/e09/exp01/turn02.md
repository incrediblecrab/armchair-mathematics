```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from collections import defaultdict
from time import monotonic
import numpy as np

def kat(d):
    e=d-d%2
    return (1<<(d-e))*sum(comb(e,i) for i in range(e//2+1,e+1))
M=max(kat(d)*kat(30-d) for d in range(2,29))
assert M==170532508
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def transpose(rows,cols):
    k=(cols+7)//8
    a=np.frombuffer(b''.join(r.to_bytes(k,'little') for r in rows),np.uint8).reshape(len(rows),k)
    t=np.packbits(np.unpackbits(a,axis=1,bitorder='little')[:,:cols].T,axis=1,bitorder='little')
    return [int.from_bytes(r.tobytes(),'little') for r in t]
def graph(d):
    ws=[]
    for u in product(*(range(x+1) for x in d)):
        if min(sum(max(0,sg*(2*c-x)) for c,x in zip(u,d)) for sg in (-1,1))>=2:
            ws.append((prod(comb(x,c) for x,c in zip(d,u)),u))
    ws.sort(reverse=True)
    W,U=map(list,zip(*ws)); n=len(U); full=(1<<n)-1
    ix={u:i for i,u in enumerate(U)}
    pred=[[] for _ in U]
    for i,u in enumerate(U):
        for h in range(5):
            for j in range(h+1,5):
                if d[h]==d[j] and u[h]<u[j]:
                    v=list(u); v[h],v[j]=v[j],v[h]
                    pred[i].append(ix[tuple(v)])
    order=sorted(range(n),key=U.__getitem__,reverse=True)
    def prop(rows):
        out=rows.copy()
        for i in order:
            for j in pred[i]: out[i]|=out[j]
        return out
    D=prop([1<<i for i in range(n)]); A=transpose(D,n)
    le=[]; ge=[]
    for j,x in enumerate(d):
        eq=[0]*(x+1)
        for i,u in enumerate(U): eq[u[j]]|=1<<i
        lo=[0]+eq.copy()+[0]; hi=lo.copy()
        for k in range(1,len(lo)): lo[k]|=lo[k-1]
        for k in range(len(hi)-2,-1,-1): hi[k]|=hi[k+1]
        le.append(lo); ge.append(hi)
    C=[]; rawcuts=[]
    for i,u in enumerate(U):
        i0=i1=z0=z1=lo=hi=full
        for j,(c,x) in enumerate(zip(u,d)):
            t=x-c+1
            i1=(i1&le[j][t])|(i0&le[j][t+1]); i0&=le[j][t]
            z1=(z1&ge[j][t])|(z0&ge[j][t-1]); z0&=ge[j][t]
            if i<400:
                lo&=le[j][c+1]; hi&=ge[j][c+1]
        C.append(i1|z1)
        if i<400:
            rawcuts.extend(((lo,i1),(hi,z1)))
    C=prop(transpose(prop(C),n))
    live=sum(1<<i for i in range(n) if not(C[i]>>i&1))
    planes=[sum(1<<i for i,w in enumerate(W) if w>>k&1) for k in range(max(W).bit_length())]
    def weight(s): return sum((s&p).bit_count()<<k for k,p in enumerate(planes))
    # Every profile on one side of such a cut conflicts with every profile
    # on the other. Extend each side by all profiles forcing its members.
    masks=[s for pair in rawcuts for s in pair]
    masks=transpose(prop(transpose(masks,n)),len(masks))
    cuts=set()
    for l,r in zip(masks[::2],masks[1::2]):
        l &= live; r &= live
        if l and r:
            assert not l&r
            cuts.add((min(l,r),max(l,r)))
    cuts=sorted(cuts,key=lambda lr:min(weight(lr[0]),weight(lr[1])),reverse=True)
    return U,W,D,A,C,live,weight,cuts
def cover(s,W,C,stop):
    rem=W.copy(); price=0
    while s:
        v=s; group=[]
        while v:
            b=v&-v; i=b.bit_length()-1
            group.append(i); v &= C[i]&~b
        delta=min(rem[i] for i in group)
        price+=delta
        if price>stop: return False
        for i in group:
            rem[i]-=delta
            if rem[i]==0: s^=1<<i
    return True
def search(g,end):
    U,W,D,A,C,live,weight,cuts=g
    stack=[(live,0,0)]
    nodes=pruned=bic=0
    while stack and monotonic()<end:
        s,f,chosen=stack.pop()
        nodes+=1
        if f>M:
            us=[U[i] for i in bits(chosen)]
            return "WIN",f,us
        if f+weight(s)<=M or cover(s,W,C,M-f):
            pruned+=1; continue
        def quality(x,y): return min(x,y),x*y
        best=(-1,-1)
        for _,i in zip(range(30),bits(s)):
            take=D[i]&s
            score=quality(weight(C[i]&s),weight(A[i]&s))
            if score>best:
                best=score
                ch=((s&~A[i],f,chosen),(s&~(C[i]|take),f+weight(take),chosen|take))
        # Rank cuts cheaply on the heaviest surviving profiles, then compute
        # exact branching scores for the shortlist. Scores affect order only.
        head=sum(1<<i for _,i in zip(range(80),bits(s)))
        shortlist=sorted(((min((l&head).bit_count(),(r&head).bit_count()),j)
                          for j,(l,r) in enumerate(cuts) if (l&head) and (r&head)),reverse=True)[:12]
        use=False
        for _,j in shortlist:
            l,r=cuts[j]
            score=quality(weight(s&l),weight(s&r))
            if score>best:
                best=score; use=True
                ch=((s&~l,f,chosen),(s&~r,f,chosen))
        bic+=use
        stack.extend(ch)
    return ("CERTIFIED" if not stack else "unfinished"),nodes,pruned,bic,len(stack)
classes=defaultdict(list)
for a in range(1,14):
    for b in range(17,30):
        classes[tuple(sorted((a,14-a,2,b-16,30-b)))].append((a,b))
done={(2,2,2,12,12),(1,1,2,13,13),(2,7,7,7,7),(1,2,2,12,13)}
todo=sorted(set(classes)-done,key=lambda d:prod(x+1 for x in d))
begin=monotonic()
for idx,d in enumerate(todo):
    t=monotonic()
    g=graph(d)
    # Share the run budget across all as-yet untested block multisets.
    sec=min(18,max(1,(begin+272-monotonic())/(len(todo)-idx)-1))
    r=search(g,monotonic()+sec)
    print(d,"rep",classes[d][0],"mult",len(classes[d]),"vertices",len(g[0]),
          "live",g[5].bit_count(),"result",r,"sec",round(monotonic()-t,2),flush=True)
    if r[0]=="WIN":
        a,b=classes[d][0]; orig=(a,14-a,2,b-16,30-b)
        order=sorted(range(5),key=orig.__getitem__)
        us=[tuple(u[order.index(j)] for j in range(5)) for u in r[2]]
        minima=tuple(min(sum(max(0,sg*(x+y-z)) for x,y,z in zip(u,v,orig))
                         for u,v in combinations_with_replacement(us,2)) for sg in (1,-1))
        total=sum(prod(comb(x,c) for x,c in zip(orig,u)) for u in us)
        assert min(minima)>=2 and total==r[1]>M
        print("ORIGINAL-ORDER CERTIFICATE",a,b,orig,us,minima,total,M,flush=True)
        break
    if monotonic()-begin>278: break
```
