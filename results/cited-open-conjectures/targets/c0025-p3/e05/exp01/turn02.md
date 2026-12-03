```python
import base64, zlib, random, math, time
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

s = r"""c-kG6ho6WA9EYDT&feQuXYW1E-h1!OarSn`xjTE^apu{ZghE1!Y{{OHl@N){L<yn#e)<dE_x*jJ=XsCOpA{_S8<sGg0(!<6hU+^zsF0%QqhQrkKRRm??-;Lyx<(9RR8-k$MrESutv^^rA_l3x!Wp5N<lq(cR72b7s4PlOIvu1t?HH*_3fF4dFp`#POmlt3Y$YW#J;=>?Hq%QPiN{=ZReBZT9z`^p6k117Cew<kwAUOx=L{3nS4;I9t+~vfWTA&@=>_fii|Q=aEZ)#l@wA6nohOn{h*3eMpa9hfRS9L*WR+Jx<<Ne1@|awjMhIe(3bKGBG*n7HW18j?$L|!=0yXDfRw;sdq*hPv@CEM)rmd2xiSklPX?2^?<kx(SV6;Y2n!D6xnW|EW#H`jrt!Ds3IZFp-DN;GLkTlAzYTCjmEm9Fm>k?@x!2$XbKz1tYb9xh`QZ&{|l_8aC^EY{QivEh_18vzrIi;tyF4B>)%;6~GG?5b==QT}LQJWa5PSjyOr}>8_OrQb*`kJn!<69EYN`o1qnX1JUGHE*@x=u<x;33m>lQ7Lwe)bZliK?J3D#jFTrL3e>BvuApB?BjkueUT}g>KMI(P}_;4b&3V=VwBhM}(emf$sX4j2cG`mQz^CSji67QbzIVMimvNBFo6h58UTd64FeK6i8W;3o`MDUA&~Ko>G#<oMQ;TQiU}n(l9Mo3k{?pElJH(9VUr3GK}x3Ngoa|L*@CB77S1)p?%CC7q>{DC}m}=@+hAg=oc1IQb{OBKGIM}Srx=b6sNeZP+eWfra|nc7oGW$rqoqZwNV~wYmEjgP(RU5VGQ?IEi-jts=+3ITM3q!wLS{+^%9%8yxwz+{V3}70+~w}P4Mc;Rm5))-?zK$XZKfovozCp3Q!ECNKPU1m&03y_{kaloSJs%5M6xf(SExqf6WP6XpBm0sIUFf?zHpGwv&=*Z8o!Ye8)-bF^4%wPb~%bCNG$;NYH)4l}63Xz$klG)*c4h@Ud*Qv%Q&SpVpZ9!lrn-NqItUJ#q_*`SSBj#x0td*3<4mCw132EtaTZ>Qm@78O-%8U+safQqXIjWDvEy#51pwO4&_Za}IOS_Q%=y#J+T2oh6TVYNIJM&^_-_fo)zlo=K>vYE<<$H%Map<Exi?d$ESz^_o3D>Sq1p{>-t1@91Q=2e=6NRhPmHb60xNfGaLZYc_J;X0Ngv56P+nrtUoz{x84<TXD=j<}!_$y>N`_d}H56nEg-&D*=nl?GUaKX3sLIp-J0qR&TljV@>)pa}=TB?$BdWQHByGq@|gDWskDCBvn;~eI}{9+uB2w)zR$SWsA$QpF-|adL_|Pdl^o!b`jymNafVky*fpG`(Hq9m~D3|nbO(r=31h(!JVCIhFh4_I}EmQx80QmI%9(-Dws-&Caq%K<b)bvX6q=gLR@o~(^XibZaVJHFE_n$F7G)al|bX&!cf(7o94S-J7}Z~cJCmW)yn^do)lGXJFw18-Rnkmbm8B!&^7+RbGPk?ZBOJPu2dSZ&6nKye(qC{ySkY5u5)wuZ-{mh>ry@?i%K%kHL1;Y``S|f0UNwyum"""
n = 416
I = np.arange(n)
gens = np.frombuffer(zlib.decompress(base64.b85decode(s)), "<u2").reshape(-1,n).astype(np.intp)
G = PermutationGroup([Permutation(p.tolist()) for p in gens])
N = int(G.order())
assert N == 251596800
_, sg = G.schreier_sims_incremental(base=[0])
H = PermutationGroup([p for p in sg if p(0)==0])
assert H.order()==604800

def transversal(gens, b):
    U = {b:I}
    queue = [b]
    for x in queue:
        for a in gens:
            y = int(a[x])
            if y not in U:
                U[y] = a[U[x]]
                queue.append(y)
    return U

U = transversal(gens,0)
assert len(U)==n
Ui = {y:np.argsort(t) for y,t in U.items()}
hg = [np.array(p.array_form) for p in H.generators]
kind = {}
tables = {}
for b in range(1,n):
    if b in kind:
        continue
    V = transversal(hg,b)
    kind.update(dict.fromkeys(V,b))
    _, strong = H.schreier_sims_incremental(base=[b])
    K = PermutationGroup([p for p in strong if p(b)==b])
    k = int(K.order())
    assert k*len(V)==604800
    rows = np.empty((k,n),dtype=np.int32)
    for i,p in enumerate(K.generate_schreier_sims(af=True)):
        rows[i]=p
    assert i+1==k
    cols = np.ascontiguousarray(rows.T)
    J = np.arange(k)
    base = [b]
    while len(J)>1:
        counts = (cols[:,J]==I[:,None]).sum(axis=1)
        x = int(counts.argmin())
        assert counts[x]<len(J)
        base.append(x)
        J = J[cols[x,J]==x]
    tables[b]=(V,rows,cols,base)
assert sorted(len(t[0]) for t in tables.values())==[100,315]

# Census H once. Each element with f fixed points is counted f times
# over the 416 point stabilizers, so this also gives exact ambient totals.
b0 = max(tables,key=lambda b:len(tables[b][0]))
V0,K0,_,_ = tables[b0]
v0 = list(V0.values())
F = np.array([(v[K0]==I).sum(axis=1) for v in v0],dtype=np.int16).ravel()
assert len(F)==604800
indices = {int(f):np.flatnonzero(F==f) for f in np.unique(F)}
mass = {}
for f,js in indices.items():
    assert f>0 and n*len(js)%f==0
    mass[f]=n*len(js)//f
mass[0]=N-sum(mass.values())
D=mass[0]
print("ambient counts by fixed points:",sorted(mass.items()),flush=True)
print("D =",D,"delta =",Fraction(D,N),"gap =",Fraction(D,N)-Fraction(89,325),flush=True)

def cycle_shape(p):
    p=p.tolist()
    seen=bytearray(n)
    out=Counter()
    for x in range(n):
        if seen[x]:
            continue
        j=x
        l=0
        while not seen[j]:
            seen[j]=1
            j=p[j]
            l+=1
        out[l]+=1
    return tuple(sorted(out.items()))

def normalized(g):
    w=int(np.flatnonzero(g!=I)[0])
    a=Ui[w][g[U[w]]]
    b=kind[int(a[0])]
    v=tables[b][0][int(a[0])]
    r=np.argsort(v)[a[v]]
    assert r[0]==b
    return r

def transporters(r,h,only_one):
    # r(0)=b. Every conjugator p with p(0)=y must send b to h(y),
    # and is exactly t*k for one element of the two-point stabilizer.
    b=int(r[0])
    V,rows,cols,base=tables[b]
    ans=0
    for y,u in U.items():
        z=int(Ui[y][h[y]])
        if z not in V:
            continue
        t=u[V[z]]
        ht=np.argsort(t)[h[t]]
        j=base[0]
        J=np.flatnonzero(cols[r[j]]==ht[cols[j]])
        for j in base[1:]:
            if not len(J):
                break
            J=J[cols[r[j],J]==ht[cols[j,J]]]
        if only_one and len(J):
            return 1
        ans+=len(J)
    return ans

rng=random.Random(241604)
covered=Counter({n:1})
reps=defaultdict(list)
records=[(1,1,n,N,((1,n),))]
def examine(g):
    f=int(np.count_nonzero(g==I))
    if covered[f]==mass[f]:
        return
    shape=cycle_shape(g)
    if any(transporters(r,g,True) for r in reps[shape]):
        return
    r=normalized(g)
    c=transporters(r,r,False)
    assert c>0 and N%c==0
    size=N//c
    order=math.lcm(*(x for x,m in shape))
    covered[f]+=size
    assert covered[f]<=mass[f]
    reps[shape].append(r)
    records.append((order,size,f,c,shape))
    print("class",order,size,f,c,shape,flush=True)
    p=g
    for e in range(2,order):
        p=g[p]
        examine(p)

start=time.monotonic()
while any(covered[f]!=a for f,a in mass.items()) and time.monotonic()-start<225:
    for f in sorted(mass):
        if covered[f]==mass[f]:
            continue
        if f:
            i=int(rng.choice(indices[f]))
            v,k=divmod(i,len(K0))
            g=v0[v][K0[k]]
        else:
            g=U[rng.randrange(n)][rng.choice(v0)[K0[rng.randrange(len(K0))]]]
        examine(g)

print("remaining mass:",{f:a-covered[f] for f,a in mass.items() if covered[f]!=a})
dr=sorted(r for r in records if r[2]==0)
print("derangement records (order,size,f,centralizer,cycle shape):",dr)
print("derangement classes missing mass",D-sum(t[1] for t in dr))
print("whole-group certificate:",len(records),sum(r[1] for r in records),
      sum(r[1]*r[2] for r in records),sum(r[1]*r[2]**2 for r in records))
print("13+21:",Fraction(sum(r[1] for r in dr if r[0] in (13,21)),N))
```
