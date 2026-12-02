```python
from base64 import b85decode, b85encode
from collections import Counter, defaultdict
from functools import lru_cache
from heapq import heapify, heappop, heappush
from itertools import combinations
from math import gcd, prod
from random import Random
from struct import iter_unpack, pack
from time import monotonic
from zlib import decompress, compress
from sympy import factorint, primerange

data = """c-kG6&u$yZ5yrnR73n5J7}c{wWhBTziy;=wo`{7XpgBtzV_^}<LLPuIeDHDe20a7XU;-aTihQRG9emuwK7efK0e1HZa@YsS#~gn6s;aB2|4z?F2beEC@K29@PyPECt2{^E&oN93guFoEmvHVmTv5a3YqqW7^9!~$5V?Zr6<oRk)>n9i4dWZE@CGiwLBLz;TiAiVL%iJ4zCj)LaB>G1@8Ind(0}3>_w?@}=`*~01V)e0_y~tT0QU!uoH(h}$x@x^z@a*K@PBb>mYl{*hkWA@ADz5{9I419hSKLKVsnwWq`wxA7m|qjt*r4NibsJb@lnzYM{A^`6w{F_omw8~9ZdUZ>hO(@u~111wYVf}HN4deWKL$sJPam^!GgF715|D>haWT<!v=Y%PvIw9_&%#Iym{91!xVkM!ehSX=C6Hnt(Ua-aQ9yDnfmCDJVuzf5$lZ*ha-<-1RRf`>rrelHVntW3-UN-?nG-$IOfEgOhz11u$$PQ#C998&sj|WB_`MO_tgK2^>SqHLak}Jqz`I~UKtx$(1F#&#$+-u{5W8IXp20wfG5@ylP8vm?nWlvn03tRty#RL?#*-_taOE~tgzG;CVgR%;F|WnFjtr6n$mDVek>WQY&DK%PowRc$a>N6w`hR}5FUt}+ls77&~tNh`ZlA^IER@<qCJ%anVTEWIsdtZM7t)<oMX|)x2E}9bLR_lD<Xeo?vk~Z7Q>P;Qj=!M{H4`-$+@$Q$OH56y*c~dB1s3$RDzyyd2Y@>H;k!9678Ba&rK&Q&U0n|Ky8@(VA%a&V_P%UnEIEdM)FI>Uz)d9mfV#|zB25omm7=wjg9ffynkb2B$50R$NtH7b>@C$o-_4zwoLSf_N?XpwB~EFX$`MiYo+5^c3gAE{pqZ<&e}+S)>$U_t}|&#Py3p>@9a{y*7_~`5FWB?w%i-4yfdfoxW;!@;=L_NPn^8x-FR;z|F%o%Ic9G=a;ZIQkh<rbs7=p0RJk@!oKZ=M8*7O(BDZY2<-Xo>U#aQVl%OUJeS9=eAVfc!8}jmz*6%qMZIVbE>GNW`X3sIHa>u!oc*j~)xi=-w-<uJPX(!qQHEHO}&z6YuKeL^hs5NP5;}=r`A)X}q{R7YK!BoHSe7|sQ)cl2Ge&yMH<=y$p^Zm;8JhJUquH!d@{l;3q^WG!KHJ{M`APm%nnyiUVT)?RdZbqBLUV^xzpa=X>aAOT_qQSSyHVwF@FN5H85HKO@LGXDPAWwqpd>D9RAAV93ej4BL)7e@WAh1sen1vv@2$48n28Sv8O&N?~O<JPk7((WkLtGa_CTpCt|9Mc7$eM-J&q6$qXKY(=O^MG8ajT$8{EBm2bB=4;O>mKnbC5Q(E_F-oGuK0vmboqaQLPOq$hZs1x`38+r0<xwWghWcwv*MC<5OF*WgPFg9+D3FKFrZGw`VRD*Fpc!4ei?id}O^n*R<!F_RQNekBU3y+_67NwDloqFGYHgVqseBqZV$ah3~aU5(@28k(yla=R`a6chDC8@Id-~A@)!x@dPF9Ozr7o^3A7&vRk8EZc$Fel{~{T5_6N1=T>G{lwQgb<FXvZ#6MVF`p5@%n9I^~$qeS@GS_57`*kk0qYiiM*O%G%>`Ust)bvn#{8}zEroP3LAN6#}gO6UOeE6w4^;xHpprwuBG$x~OQ}~h^r`q8dwL50sG3S5GNADQhOk4l#p7M`&fvRp%$p=*F3o72_YU8DH6RF}(s#>+Gqtez2AGFdKD$GO0dsp$!Rd^aJ-%u}N#rsw9epQ&vs+6g_IqkaQ9iqRXzo~l3l^c>7sdL4BsCsmjrY-3!#cidBpAbR4r+;6yf|I$&N$zl>UQXhHd{8}c;!n^KKck&bl%S)cJ3&6MJ%Q{`RuQME#wqvW)F*%1D$ZKS8S9)mO=k|x8RCIU#_%jco*~C){{y2AkjM"""
codes = [v for v, in iter_unpack("<I",decompress(b85decode(data)))]
assert len(set(codes)) == 615

def insert(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:
            B[k]=v
            return
        v^=B[k]

@lru_cache(maxsize=200000)
def loc(v,p):
    assert v
    if not p: return int(v<0)
    n=0
    while v%p==0:
        n^=1
        v//=p
    if p==2: return n|((((v-1)//2)&1)<<1)|((((v*v-1)//8)&1)<<2)
    return n|(int(pow(v%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p: return a&b
    u,v=a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1)^(u*(b>>2))^(v*(a>>2))
    return (u*v*((p-1)//2)^u*(b>>1)^v*(a>>1))&1

@lru_cache(None)
def supp(n): return tuple(map(int,factorint(n)))

def rank(e):
    dif=[v-u for u,v in combinations(e,2)]
    S=sorted({2}.union(*(supp(d) for d in dif)))
    G,rows=[-1]+S,{}
    for p in [0]+S:
        L=1 if not p else 3 if p==2 else 2
        B={}
        def take(b): insert(B,sum(v<<(j*L) for j,v in enumerate(b[:4])))
        for r in e:
            a=[r-z for z in e]
            a[a.index(0)]=prod(t for t in a if t)
            take(tuple(loc(t,p) for t in a))
        if p and len(B)<2*L:
            levels=set(range(-3,4))
            for d in dif:
                k=0
                while d%p==0: k,d=k+1,d//p
                levels.update(range(max(0,k-2),k+5))
            for k in sorted(levels):
                if len(B)==2*L: break
                den,step=p**max(-k,0),p**max(k,0)
                c=loc(den,p)
                for r in e:
                    if len(B)==2*L: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a=[den*(r-z)+u*step for z in e]
                        if 0 in a: continue
                        b=[loc(t,p)^c for t in a]
                        if not (b[0]^b[1]^b[2]^b[3]^b[4]): take(b)
                        if len(B)==2*L: break
        assert len(B)<=2*L
        table=[sum(hil(loc(g,p),s,p)<<i for i,g in enumerate(G)) for s in range(1<<L)]
        for w in B.values():
            b=[(w>>(j*L))%2**L for j in range(4)]
            f=b[0]^b[1]^b[2]^b[3]
            insert(rows,sum(table[t^f]<<(j*len(G)) for j,t in enumerate(b)))
    ans=4*len(G)-len(rows)-4
    assert ans>=0
    return ans

def logarithm(e,X,Y,p):
    M=p*p
    def trim(a):
        a=[i%M for i in a]
        while a and not a[-1]: a.pop()
        return a
    def add(a,b,sg=1):
        a=list(a)+[0]*max(0,len(b)-len(a))
        for i,z in enumerate(b): a[i]+=sg*z
        return trim(a)
    def mul(a,b):
        if not a or not b: return []
        c=[0]*(len(a)+len(b)-1)
        for i,z in enumerate(a):
            for j,w in enumerate(b): c[i+j]+=z*w
        return trim(c)
    def div(a,b):
        assert b and b[-1]==1
        a=list(a)
        q=[0]*max(0,len(a)-len(b)+1)
        for i in reversed(range(len(q))):
            z=q[i]=a[i+len(b)-1]
            for j,w in enumerate(b): a[i+j]=(a[i+j]-z*w)%M
        return trim(q),trim(a)
    def rem(a,b): return div(a,b)[1]
    def exact(a,b):
        q,r=div(a,b)
        assert not r
        return q
    def inv(a,u):
        s,t=(rem(a,u)+[0,0])[:2]
        if len(u)==2: return [pow(s,-1,M)] if s%p else None
        c,b,_=u
        n=(s*(s-b*t)+c*t*t)%M
        return trim([(s-b*t)*pow(n,-1,M),-t*pow(n,-1,M)]) if n%p else None
    f=[1]
    for r in e: f=mul(f,[-r,1])
    def reduce(u,v):
        if len(u)<=3: return u,rem(v,u)
        w=exact(add(f,mul(v,v),-1),u)
        if len(w)!=3 or not w[-1]%p: return None
        w=trim([t*pow(w[-1],-1,M) for t in w])
        return w,rem([-t for t in v],w)
    def double(D):
        u,v=D
        iv=inv(mul([2],v),u)
        if iv is None: return None
        k=rem(mul(exact(add(f,mul(v,v),-1),u),iv),u)
        return reduce(mul(u,u),add(v,mul(u,k)))
    def join(D,E):
        u,v=D
        h,w=E
        iv=inv(u,h)
        if iv is None: return None
        k=rem(mul(add(w,v,-1),iv),h)
        return reduce(mul(u,h),add(v,mul(u,k)))
    def ev(a,x):
        z=0
        for w in reversed(a): z=(z*x+w)%M
        return z
    assert ev(f,X)==Y*Y%M
    chi=[0]+[-1]*(p-1)
    for i in range(1,p): chi[i*i%p]=1
    d=chi.index(-1)
    N1=p+1+sum(chi[ev(f,x)%p] for x in range(p))
    N2=p*p+1+sum(chi[prod((a-r)**2-d*b*b for r in e)%p] for a in range(p) for b in range(p))
    n=(N1*N1+N2)//2-p
    jumps={1:([(-X)%M,1],[Y])}
    k=1
    while 2*k<=n:
        v=double(jumps[k])
        if v is None: break
        k*=2
        jumps[k]=v
    for a,b in ((1,4),(1,8),(2,8),(4,16)):
        if a in jumps and b in jumps:
            v=join(jumps[a],jumps[b])
            if v is not None: jumps[a+b]=v
    steps=sorted(jumps,reverse=True)
    pts=[]
    for x in range(p):
        z=ev(f,x)
        for y in range(1,p):
            if (y*y-z)%p==0:
                w=(y+p*((z-y*y)//p)*pow(2*y,-1,p))%M
                pts.append((x,w))
    if len({x for x,y in pts})<2: return None
    rng=Random(p+e[-1])
    for _ in range(10):
        (a,s),(b,t)=rng.sample(pts,2)
        if a==b: continue
        m=(t-s)*pow(b-a,-1,M)%M
        T=mul([-a,1],[-b,1]),trim([s-m*a,m])
        D,j=T,0
        while j<n:
            for k in steps:
                if k<=n-j:
                    U=join(D,jumps[k])
                    if U is not None: break
            else: break
            D,j=U,j+k
        if j!=n: continue
        du=add(D[0],T[0],-1)
        assert all(z%p==0 for z in du+add(D[1],T[1],-1))
        la=-(ev(du,a)//p)*pow(2*s*(a-b),-1,p)%p
        lb=-(ev(du,b)//p)*pow(2*t*(b-a),-1,p)%p
        L,H=(la+lb)%p,(a*la+b*lb)%p
        if L or H: return n,(L,H),H*pow(L,-1,p)%p if L else None
        return None
    return None

primes=list(primerange(11,60))
squares={p:{x*x%p for x in range(1,p)} for p in primes}
indices={}
inc=defaultdict(dict)
for c in codes:
    d=[2*j+2-(c>>28) for j in range(28) if c>>j&1]
    B=tuple(sorted((d[-1]+s*v)//2 for v in d for s in (-1,1)))
    indices[c]=B
    for ss in combinations(B,6):
        b=ss[0]
        g=gcd(*(x-b for x in ss))
        I=tuple((x-b)//g for x in ss)
        J=tuple(I[-1]-x for x in reversed(I))
        if J<I: I,b,g=J,ss[-1],-g
        inc[I][c]=(b,g)
@lru_cache(None)
def possible(c,p):
    # For integral base slope t, the nonzero residues of all TEN terms
    # must share one quadratic character. Nonintegral t reduces to infinity.
    B=indices[c]
    return tuple(t for t in range(p)
                 if len({(t+i)%p in squares[p] for i in B if (t+i)%p})<=1)

left=set(codes)
queue=[(-len(cs),I[-1],I) for I,cs in inc.items()]
heapify(queue)
hist,coverage=Counter(),Counter()
certs=0
deadline=monotonic()+245
while queue and left and monotonic()<deadline:
    neg,span,I=heappop(queue)
    subset=inc[I].keys() & left
    if not subset: continue
    if -neg!=len(subset):
        heappush(queue,(-len(subset),span,I))
        continue
    K=prod(I[1:])
    raw=sorted(-K//i for i in I[1:])
    r=raw[0]
    h=prod(int(p)**(int(v)//2) for p,v in factorint(gcd(*(x-r for x in raw))).items())
    e=tuple((x-r)//(h*h) for x in raw)
    ub=rank(e)
    hist[ub]+=1
    if ub>1: continue
    for p in primes:
        if K*h%p==0 or len({z%p for z in e})<5: continue
        M=p*p
        X=-r*pow(h,-2,M)%M
        Y=K*K*pow(h,-5,M)%M
        candidates={}
        for c in subset:
            b,g=inc[I][c]
            if g%p==0: continue
            ts={(t+b)*pow(g,-1,p)%p for t in possible(c,p)}
            if not ts<={-i%p for i in I}: continue
            disks={X%p}
            for t in ts:
                disks.add(None if t==0 else (K*pow(t,-1,p)-r)*pow(h,-2,p)%p)
            candidates[c]=disks
        if not candidates: continue
        cert=logarithm(e,X,Y,p) if ub else (None,None,"rank zero")
        if cert is None: continue
        n,v,zero=cert
        solved={c for c,disks in candidates.items() if zero not in disks}
        if not solved: continue
        # The infinity-of-slope disks already contain +/-P. All other
        # retained disks contain rational branches. Rank zero or the unit
        # annihilating differential proves uniqueness in every such disk.
        certs+=1
        coverage[ub]+=len(solved)
        if certs<=6:
            c=min(solved)
            print("CERT base",indices[c],"sextet",I,"embedding",inc[I][c],"rank <=",ub,
                  "p",p,"#J",n,"log",v,"zero x",zero,"allowed x disks",candidates[c],
                  "new bases",len(solved),flush=True)
        left-=solved
        subset-=solved
        if not subset: break
print("distinct sextets available",len(inc),"rank bounds tested",sorted(hist.items()),
      "Chabauty certificates",certs,"bases excluded by rank",dict(coverage))
print("five-pair bases remaining",len(left),"even/odd",dict(Counter(c>>28 for c in left)),
      "queue exhausted",not queue)
print("remaining first bases",[indices[c] for c in sorted(left)[:5]])
print("REMAINDER",b85encode(compress(b"".join(pack("<I",c) for c in sorted(left)),9)).decode())
```
