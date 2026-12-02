```python
from tempfile import NamedTemporaryFile
helpers = r'''
from math import comb, prod
from time import monotonic

def C(k):
    return comb(2*k,k)//(k+1)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def build(n,D,h):
    # At t=0 there are n vertices; insert t more on (h,h+1).
    D=list(dict.fromkeys(tuple(sorted(e)) for e in D))
    assert all(1<b-a<n-1 for a,b in D)
    H=n-2
    P=[]
    for d in range(H+1):
        poly=[1]
        for i in range(1,H+1):
            a,b=(4*i-2,4) if i<=d else (i+1,1)
            poly=[a*x+b*y for x,y in zip(poly+[0],[0]+poly)]
        P.append(poly)
    cat=[C(d) for d in range(H+1)]
    W={}
    def rec(s,j,faces):
        fixed=1
        grow=None
        for face in faces:
            d=len(face)-2
            if h in face and (h+1)%n in face:
                assert grow is None
                grow=d
            else:
                fixed*=cat[d]
        W[s]=[fixed*x for x in P[grow]]
        for k in range(j,len(D)):
            a,b=D[k]
            for i,f in enumerate(faces):
                if a in f and b in f:
                    u,v=sorted((f.index(a),f.index(b)))
                    l,r=f[u:v+1],f[v:]+f[:u+1]
                    assert min(len(l),len(r))>=3
                    rec(s|(1<<k),k+1,faces[:i]+faces[i+1:]+[l,r])
                    break
    rec(0,0,[tuple(range(n))])
    for i in range(len(D)):
        bit=1<<i
        for s,w in W.items():
            if s&bit:
                W[s^bit]=[a-b for a,b in zip(W[s^bit],w)]
    assert list(map(sum,zip(*W.values())))==P[H]
    assert all(w[0]>=0 for w in W.values())
    for i,(a,b) in enumerate(D):
        if (b-a==2 and h not in (a,a+1)) or (b-a==n-2 and h in range(a,b)):
            assert list(map(sum,zip(*(w for s,w in W.items() if s>>i&1))))==P[H-1]
    return D,{s:w for s,w in W.items() if any(w)},P[H-1]

def certify(W,j,target,deadline):
    # A family using a singleton trace is contained in a single chord star,
    # whose actual Catalan product is at most the ear star for every t.
    M=sorted((s for s,w in W.items() if s.bit_count()>=2 and w[j]>0),
             key=lambda s:(-W[s][j],s))
    wt=[W[s][j] for s in M]
    d=max((s.bit_length() for s in M),default=0)
    hits=[0]*d
    levels=[0]*(d+1)
    for i,s in enumerate(M):
        bit=1<<i
        levels[s.bit_count()]|=bit
        for k in bits(s):
            hits[k]|=bit
    adj=[]
    for s in M:
        a=0
        for k in bits(s):
            a|=hits[k]
        adj.append(a)
    levels=[a for a in levels if a]
    calls=0
    def go(U,room):
        nonlocal calls
        calls+=1
        if calls%128==0 and monotonic()>deadline:
            raise TimeoutError
        if room<0:
            return []
        uncolored=U
        while uncolored:
            avail=uncolored
            breakcost=wt[(avail&-avail).bit_length()-1]
            room_for_cover[0]-=breakcost
            if room_for_cover[0]<0:
                break
            while avail:
                bit=avail&-avail
                i=bit.bit_length()-1
                uncolored^=bit
                avail&=~adj[i]
        else:
            return None
        for level in levels:
            cand=U&level
            while cand:
                bit=cand&-cand
                i=bit.bit_length()-1
                cand^=bit
                U^=bit
                newroom=room-wt[i]
                room_for_cover[0]=newroom
                ans=go(U&adj[i],newroom)
                if ans is not None:
                    return [M[i]]+ans
        return None
    room_for_cover=[target]
    try:
        witness=go((1<<len(M))-1,target)
    except TimeoutError:
        return 'timeout',calls,None
    if witness is not None:
        assert sum(W[s][j] for s in witness)>target
        assert all(a&b for i,a in enumerate(witness) for b in witness[:i])
        return 'excess',calls,witness
    return 'pass',calls,None

def evalpoly(a,x):
    v=0
    for c in reversed(a):
        v=v*x+c
    return v

def first_positive(a):
    # Exact on the integer ray: past R the leading term dominates by Cauchy's bound.
    while a and not a[-1]:
        a.pop()
    if not a:
        return None
    R=2+max((abs(x)//abs(a[-1]) for x in a[:-1]),default=0)
    def visit(lo,hi):
        if lo>hi:
            return None
        if evalpoly(a,lo)>0:
            return lo
        shifted=[sum(a[k]*comb(k,i)*lo**(k-i) for k in range(i,len(a))) for i in range(len(a))]
        if all(x<=0 for x in shifted):
            return None
        # Coefficients of (1+z)^d f((lo+hi*z)/(1+z)); z>=0 covers [lo,hi).
        L=hi-lo
        d=len(a)-1
        if all(sum(shifted[i]*L**i*comb(d-i,k-i) for i in range(k+1))<=0 for k in range(d+1)):
            return None
        if lo==hi:
            return None
        mid=(lo+hi)//2
        x=visit(lo+1,mid)
        return x if x is not None else visit(mid+1,hi)
    return visit(0,R)

def check(label,n,D,h,budget):
    start=monotonic()
    D,W,target=build(n,D,h)
    print(label,'base n',n,'chords',len(D),'nonempty traces at base / polynomial support',
          sum(s!=0 and w[0]>0 for s,w in W.items()),sum(s!=0 for s in W),flush=True)
    successes=nodes=0
    for j in range(len(target)):
        status,k,F=certify(W,j,target[j],start+budget)
        nodes+=k
        if status=='excess':
            diff=[sum(W[s][i] for s in F)-c for i,c in enumerate(target)]
            t=first_positive(diff)
            if t is not None:
                num=evalpoly(diff,t)*C(t)
                den=prod(t+i+1 for i in range(1,n-1))
                assert num>0 and num%den==0
                print('COUNTEREXAMPLE',label,'n',n+t,'t',t,'base D',D,'stretch side',h,
                      'masks',F,'star',C(n+t-3),'gain',num//den,flush=True)
                return
            print('nonpositive candidate from coefficient',j,flush=True)
        elif status=='timeout':
            print('timeout on coefficient',j,flush=True)
            break
        else:
            successes+=1
    print(label,'certified coefficients',successes,'/',len(target),'nodes',nodes,
          'seconds',round(monotonic()-start,2),flush=True)

def labels(m,g,h,p,q):
    old=[]
    blocks={}
    n=0
    for i in range(m):
        old.append(n)
        n+=1
        k=p if i==g else q if i==h else 0
        blocks[i]=list(range(n,n+k))
        n+=k
    return n,old,blocks
'''
with NamedTemporaryFile('w',prefix='kalai-endpoints-',suffix='.py',delete=False) as f:
    f.write(helpers)
    print("Helper for subsequent runs:",f.name,flush=True)
exec(helpers)
for p in range(1,7):
    q=max(1,5-p)
    n,v,B=labels(8,0,4,p,q)
    # Stronger than just chords incident to marked endpoints: every interior
    # chord with two original endpoints, including both stretched old sides.
    D=[(a,b) for i,a in enumerate(v) for b in v[i+1:] if 1<b-a<n-1]
    check(('octagon-full-old',p,q),n,D,B[4][-1],34)
```
