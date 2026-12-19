```python
from functools import lru_cache as memo
from collections import Counter
from itertools import product

B = 96
S = 1 << B
orders = (*range(35,42), *range(21,35), *range(42,50))
logged = (605434466932,247167586112,100905744488,41194597685,
          16817624080,6865766280,2802937346)

def bracket(count, rank):
    l,h = 0,8*S
    assert count(l)>=rank and count(h)<rank
    while h-l>1:
        x=(l+h)//2
        if count(x)>=rank: l=x
        else: h=x
    return l,h

def pathcount(W,x):
    u,v=1,x
    last=1
    changes=0
    for i in range(len(W)+1):
        if v:
            sg=1 if v>0 else -1
            changes+=sg!=last
            last=sg
        if i<len(W): u,v=v,x*v-(W[i]*u<<(2*B))
    return changes

@memo(None)
def pathgap(W):
    a,b=bracket(lambda x:pathcount(W,x),1)
    c,d=bracket(lambda x:pathcount(W,x),2)
    return a-d,b-c

def W(i,j,ell):
    return ((i,) if i else ())+ (1,)*(ell-1) + ((j,) if j else ())

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,d in enumerate(b):
                if d: v[i+j]+=c*d
    return tuple(v)

def sub(a,b):
    v=list(a)
    for i,d in enumerate(b): v[i]-=d
    return tuple(v)

@memo(None)
def polys(H):
    # The canonical rooted tree is the sorted tuple of its child trees.
    P,Q=(0,1),(1,)
    for child in H:
        A,C=polys(child)
        P,Q=sub(mul(P,A),mul(Q,C)),mul(Q,A)
    return P,Q

def ev(P,x):
    a=P[-1]
    for j,c in enumerate(reversed(P[:-1]),1):
        a=a*x+(c<<(B*j))
    return a

@memo(None)
def derivs(P):
    row=[P]
    while len(P)>1:
        P=tuple(j*P[j] for j in range(1,len(P)))
        row.append(P)
    return row

def countpoly(P,x):
    # Descartes is exact for a real-rooted polynomial shifted by x/S.
    last=0
    changes=0
    for D in reversed(derivs(P)):
        c=ev(D,x)
        if c:
            s=1 if c>0 else -1
            changes+=last!=0 and s!=last
            last=s
    return changes

@memo(None)
def limb(H):
    P,Q=polys(H)
    c=countpoly(P,2*S)
    if not c: return None
    if c==1:
        # There is only one root >2, and it is simple (Perron).
        l,h=2*S,8*S
        while h-l>1:
            x=(l+h)//2
            if ev(P,x)<=0: l=x
            else: h=x
    else:
        l,h=bracket(lambda x:countpoly(P,x),1)
        h+=1
    assert ev(P,h)>0
    return l,h,P,Q

@memo(maxsize=80000)
def vals(H,x):
    _,_,P,Q=limb(H)
    return ev(P,x),ev(Q,x)

def screen(A,C,u):
    a=limb(A); c=limb(C)
    if a is None or c is None: return "small radius"
    x=min(a[1],c[1])+u
    if max(a[0],c[0])>=x: return "separation"
    if x>=max(a[1],c[1]):
        p,q=vals(A,x)
        v,w=vals(C,x)
        assert min(p,q,v,w)>0
        if (q*w<<(2*B))>=p*v: return "resolvent"
    return "rank"

@memo(None)
def broom(k,D):
    H=((),)*k
    for _ in range(D): H=(H,)
    return H

@memo(None)
def shapes(h,D,b):
    # w=0, root a=D, off-path neighbors of w next. Add displaced
    # vertices in any parent-before-child order, never as children of w.
    k=h-D-1-b
    parents=list(range(D))+[0]*k
    out=set()
    def gen():
        t=len(parents)+1
        if t==h:
            adj=[[] for _ in range(h)]
            for j,i in enumerate(parents,1):
                adj[i].append(j); adj[j].append(i)
            def enc(i,p):
                return tuple(sorted(enc(j,i) for j in adj[i] if j!=p))
            out.add(enc(D,-1))
        else:
            for i in range(1,t):
                parents.append(i); gen(); parents.pop()
    gen()
    return out

pos={
 21:[(10,5,0,5,1),(10,5,0,5,2),(10,5,0,5,3),
     (10,5,1,6,1),(10,5,1,6,2),(10,5,2,6,1),(10,5,2,6,2)],
 22:[(11,5,1,5,1),(11,5,1,5,2),(11,5,1,5,3),
     (11,5,2,5,2),(11,5,2,5,3),(11,5,3,5,3),
     (11,6,1,6,1),(11,6,1,6,2),(11,6,2,6,2)]
}

for n in orders:
    com={k:pathgap(W(k,k,n-2*k)) for k in range((n-2)//2+1)}
    best=min(com,key=lambda k:com[k][1])
    assert all(com[j][0]>com[best][1] for j in com if j!=best)
    u=(((com[best][1]+65535)>>16)<<16)
    if 35<=n<=41: u=(logged[n-35]+2)<<32
    assert com[best][1]<=u and u*n*n<S and 162*u<S

    # Rebuild ALL zero-defect pairs independently of the bucket output.
    cnt=Counter()
    ranked=[]
    for h in range(6,n//2+1):
        j=n-h
        for da in range(h):
            ka=h-da-1
            A=broom(ka,da)
            if limb(A) is None: continue
            for dc in range(j):
                kc=j-dc-1
                if h==j and da>dc: continue
                C=broom(kc,dc)
                if limb(C) is None: continue
                stage=screen(A,C,u)
                cnt[stage]+=1
                if stage=="rank":
                    ell=da+dc+2
                    low,up=pathgap(W(ka,kc,ell))
                    label="winner" if ka==kc==best else "loss"
                    assert label=="winner" or low>com[best][1]
                    ranked.append((ka,kc,da,dc,label))
    print("brooms",n,dict(cnt),ranked,flush=True)

    if n in pos:
        cnt=Counter(); pairs=set(); prof=[]; ranks=[]
        for h,da,ba,dc,bc in pos[n]:
            A=shapes(h,da,ba); C=shapes(n-h,dc,bc)
            prof.append((len(A),len(C)))
            for X,Y in product(A,C): pairs.add(tuple(sorted((X,Y))))
        for A,C in pairs:
            stage=screen(A,C,u)
            cnt[stage]+=1
            if stage!="rank": continue
            p,q=polys(A); v,w=polys(C)
            P=sub(mul(p,v),mul(q,w))
            a,b=bracket(lambda x:countpoly(P,x),1)
            c,d=bracket(lambda x:countpoly(P,x),2)
            below=[k for k,(l,r) in com.items() if b-c<l]
            above=[k for k,(l,r) in com.items() if a-d>r]
            ranks.append((a,b,c,d,below,above))
            if best not in above:
                print("inspect explicit rooted join",A,C,flush=True)
        print("positive defect",n,"bucket sizes",prof,"distinct pairs",len(pairs),
              "dispositions",dict(cnt),"rank certificates",ranks,flush=True)
```
