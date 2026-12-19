```python
import base64, zlib, random, time
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

enc = [
'c$@{n1Aq_!0KmX4+tz2>wr$(CZQHhO+qP}nuDe7oCN+VHU{LDYpI9^@57qd|YbMf*7sTcaS&2e8dpe0CJm4t7EJkU^lgB#tpfMLIW)hN;&?HVEw$X{^U^h|15@aAaxtYRxs#}2UY@wsMNMTFgklPD9;s!G)Ok@L@+?0lQhV9KvBPNRF3Bp+_QJEY>H-^gz>oAAX*E-ZClznVKFN^q|W^5-U(AJg&v6iDbMmx6A+X|L69IMDlA?K0TknScKBkW6KGm@Bsej)-LI7t|5(#DZoXFm-cODQLl%g&@C9;F$?G~V%>!p<U!)r{#?3NqT~L}j>PDPSifx`J`!cQtER%Q{k<&Wy%#GgYWfbN?}dhNL4r`Pj=o+R&3xo}#j84Z$_0Q^{HsbvBoIOb$;l$FV*m5?|>~TkbHQnLMNvqnN{C?la!_W}_ngc*;zpI+&`|V+myp;5Z5C;TWd!nJ;v<8*wSeAU{xuV05A>KhPQmHj7z}NN_iBfL8>V)SNCNJr$_VL1J*4g#_Xyq3LH@(%Zz^b~mxN=tFOs6WVzWV<U0M!~j#7g*0|EgefUYGBcUkR*bWzRUB#!Qm}`&B%mZ+nCt|<ag#C}VgSY6#a~wPoxGH_obhaAYtD0zSyuHfktxbFD>}wz)^!<wXy8XW@`R~2H9qZWVJKSJ+8xZbowu28SL%6%G<5X{<^4r}cQS;5Ze=dfC{BIC(8VF1V>pt)kw$WoaZN-}V=|BoE?_AgjAJ&Zn9oaOceeRyL2~{B%d4@`',
'c$@{n1Aq_!0KmX4+tz2>wr$(CZQHhO+qP}nuDgfKaUbJNYf(oV-rmmV1+n}^FoQbQnmz{$a+ogWqAc&IW;m<Rn5f<%7BSgG2Wt?-8!V?0|43&Ix6s%&=HL}$dC4%c_<&=CqBbc=#18rphWPBFyZLNJMH~8>guJB`&)CB(LOaGXtS2rR>Bl)v(Spv@vYWx}Nilm973k?O^OK&2%<}*hSwVHbF`lpVF%27;L>jAllk(<v8ubXmNe0-2w9IrOg{bU0in5x6^rfv;$xT-$S%<D1X9_8eXHq)QmZpv{JSkbrG6s{Kq-Hg_zbRm3v(V9M)VDfWX+><>P=Ke*Ba?ajNpQ-UjB#Xe4JQakWMmL^NyiX|+uTkBCN(9fU^2@Sj0nyq6PHM2W@6C5{_du=ldWS8gEEv6Y$Ju03E)13?M^9+(2Hw4p*Sn~L}3;a#pERRF`;ZpHWxC3T0CL{bLmexLK<LLuM*fw3^cnXNkTVbnvd^9AtHa+$_$6o$RVb-0wF16T-&jP=0tN8fhgj1H#3qhH1RT{DQiMQn3uDJCM?m-YZ7a6i&ez&1GT+KMyEK=R79e^85rtB_Y=cWYClsM(FJ@Vy>po51WP-Ck{%*~_3UK}n_0!{EF~xRm~AJU65sZmCmw;k!geMzhG=vo4h{H77+V^hsb*s*?F>O*&v2W+<Y6zZJi;{Rn#&6mcRGV?&0u?w(}GsAK2!NYBnMK$0mQa6M_I%hdYIq46e9s6?d*GIlG)SLH3DT!%xC@sjaaeK']
n, N = 416, 251596800
I = np.arange(n, dtype=np.int32)
a,b = [np.frombuffer(zlib.decompress(base64.b85decode(s)),dtype='<u2').astype(np.int32) for s in enc]
G = PermutationGroup([Permutation(g.tolist()) for g in (a,b)])
assert G.order()==N
base = G.base
T = [np.array([p.array_form for p in tr.values()],dtype=np.int32) for tr in G.basic_transversals]
L,R = T[:2]
Li,Ri = L.argsort(axis=1),R.argsort(axis=1)
tail = I[None,:]
for tr in reversed(T[2:]):
    tail = np.concatenate([g[tail] for g in tr])
assert len(L)*len(R)*len(tail)==N
u,v = base[:2]
assert np.all(tail[:,u]==u) and np.all(tail[:,v]==v) and np.all(R[:,u]==u)
nbr, = [sorted(o) for o in G.stabilizer(u).orbits() if len(o)==100]
A = np.zeros((n,n),dtype=np.int8)
for l in L:
    A[l[u],l[nbr]]=1
assert np.array_equal(A,A.T) and np.all(A.sum(axis=1)==100)
print("base",base,"transversal sizes",list(map(len,T)),flush=True)

def signature(x):
    p=x.copy()
    lengths=np.zeros(n,dtype=np.int64)
    patterns=np.zeros(n,dtype=np.int64)
    k=1
    while True:
        lengths[(p==I)&(lengths==0)]=k
        if np.array_equal(p,I):
            break
        assert k<53
        patterns=2*patterns+A[I,p]
        p=x[p]
        k+=1
    c=patterns*512+lengths
    vals,colors,counts=np.unique(c,return_inverse=True,return_counts=True)
    return (k,tuple(zip(vals.tolist(),counts.tolist()))),colors

def refine(colors,x):
    for _ in range(2):
        ix=np.argsort(colors)
        starts=np.r_[0,np.flatnonzero(np.diff(colors[ix]))+1]
        m=np.add.reduceat(A[:,ix],starts,axis=1,dtype=np.int16)
        _,colors=np.unique(np.column_stack((colors,colors[x],m)),axis=0,return_inverse=True)
        colors=colors.reshape(-1)
    return colors

# Count h in G satisfying h[x]=y[h], or stop at the first one.
# Every h has the unique form l[r[t]] for t in the enumerated tail.
# Both sides are in G, so equality on the Schreier-Sims base is sufficient.
def conjugators(x,c,y,d,first):
    keys=n*tail[:,x[u]]+tail[:,x[v]]
    srt=np.argsort(keys)
    keys=keys[srt]
    ans=0
    for i in np.flatnonzero(d[L[:,u]]==c[u]):
        l,li=L[i],Li[i]
        j=np.flatnonzero(d[l[R[:,v]]]==c[v])
        want=n*Ri[j,li[y[l[u]]]]+Ri[j,li[y[l[R[j,v]]]]]
        lo=np.searchsorted(keys,want)
        cnt=np.searchsorted(keys,want,side='right')-lo
        total=int(cnt.sum())
        if not total:
            continue
        jj=np.repeat(j,cnt)
        tt=srt[np.arange(total)+np.repeat(lo-(np.cumsum(cnt)-cnt),cnt)]
        for w in base[2:]:
            keep=l[R[jj,tail[tt,x[w]]]]==y[l[R[jj,tail[tt,w]]]]
            jj,tt=jj[keep],tt[keep]
            if not len(tt):
                break
        if len(tt) and first:
            return 1
        ans+=len(tt)
    return ans

rng=random.Random(224416)
letters={'a':a,'A':a.argsort(),'b':b,'B':b.argsort()}
bykey=defaultdict(list)
visits=Counter()
rows=[(1,416,N,1,'id',1)]
mass=1
start=time.monotonic()
for trial in range(1,20001):
    word=''.join(rng.choices('aAbB',k=rng.randrange(16,54)))
    g=I
    for s in word:
        g=g[letters[s]]
    x=g
    power=1
    while not np.array_equal(x,I):
        key,c=signature(x)
        visits[key]+=1
        # Skipping rediscovery attempts cannot affect the class-sum certificate.
        if visits[key]<=5 or (not bykey[key]) or visits[key]%53==0:
            c=refine(c,x)
            if not any(conjugators(z,e,x,c,True) for z,e in bykey[key]):
                cen=conjugators(x,c,x,c,False)
                assert cen>0 and N%cen==0
                size=N//cen
                row=(key[0],int(np.count_nonzero(x==I)),cen,size,word,power)
                bykey[key].append((x.copy(),c))
                rows.append(row)
                mass+=size
                print("CLASS (order,fix,centralizer,size,word,power)",row,"remaining",N-mass,flush=True)
                assert mass<=N
        if mass==N:
            break
        x=g[x]
        power+=1
    if mass==N or time.monotonic()-start>235:
        break
print("Class count",len(rows),"size sum",mass,"residual",N-mass,"trials",trial)
z=[r for r in rows if r[1]==0]
D=sum(r[3] for r in z)
print("Zero classes (order,centralizer,size), with repetitions:", sorted((r[0],r[2],r[3]) for r in z))
print("Known zero mass",D,"difference from exact histogram",115379640-D)
if mass==N:
    assert D==115379640 and sum(r[1]*r[3] for r in rows)==N and sum(r[1]**2*r[3] for r in rows)==3*N
    print("CERTIFIED",D,Fraction(D,N),325*D-89*N)
```
