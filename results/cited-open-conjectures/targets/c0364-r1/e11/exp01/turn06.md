```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter, defaultdict
from hashlib import sha256
import base64, json, zlib

# Replay the entire Turn 5 catalog with Python integers, no LP solver,
# and an independent Horn list from Jacobi-Trudi and horizontal Pieri.
blob = r"""c-oztS<>7f41_N<4`z{No#n6G{~ECkUSL?dr}C0YKH8FKK%N=?{{EbOf_$9U&+^gZ&%e*#-xjy{ar@skS^WN&f5$&Qq+8$U8V0Culc6EHwNdv*^&?UQD$DW)a~R=zN~nfHk)NdRJtTIuiv+f%l|XbqCy<5~3AD$q)et6={E&@#h<&*S&&gmvWt2+BFk^XlcyRxZVg=X$oCbW8vAw9iCH(?L>Gr&q$(nk|UYrdy!Xz507c^2YXhjb+!lF>5``QgqpeG2$d6Gq#=K9a>MfsLI)+H2W0^d=3pSZZ{7YD?cz$!**l2)&wVuAWAD_^bDduV@eyT?j3B%<5FJ;HYb)HeyPvrHnc$S4^xy5P>ePSB9S1((qXi_RmJ>$pEQ<z=)n-lUIjbSPT3Fg75|^oQs+OTUbCmj2l*Alauj<ehxeu8A~M(g?}!QVEY&D$`y=`)m0g8yg8cGqO$+&~XB(kpXIwdnBMH2WhCJ5t2WZISmEM+#L(l`<2P8-iEH~tC2&>Gifb{IW}6$nGat{U|V#V&8S3S2hKh(93AYEcZlx-JzRV^bsf&6&{IF)BEUK4UV`^iU+Ju0cqDKu(+}M+49Q=?dMa2?1?#C`J(a7ca`n`zo*0g*?~RJ$;)%w!rK)p#J`xuJZc}955;vW<E!4hhKR0s`;2>XR4vCNP)rCg_H%=Y*)h3LuGL35&zJh368}eA@=5x414$(^-qNl{9B|5^iTdD;SJ3*XaoPt)au*vhSTxV0-gwZx(w5gS6+{!a<<r%f|_P2Y;ahZz%M>sCic&wP?E^z8N3uX3`=ZCTeQ<|wnpehlnN?<suzQ6bo;)%w!gCSFxxakbKL;VbP9k+WI7*P;R|Ivl<v=Oc2g>-=t1w9u45pUkyo;X4;j=Zm-<l6-^O^CEtoC@S+uV_KuGj%hr&K@<g^O%!EZmXsf5^_fcg22RuvPT<%BE+<X+@Dc6JZXXH{!ZMu*o}&PQ%Zf)AJpMgH>E0L4s@P5XqP+AFx1Q^3AkCxvtw2=DNhg#hbt`HIU?veBIr3H+&LoLIU?{mBJerFeKhq_CU~O^!ksBXo+(0}DN>y&it%v#*Xt^U)9PTd%5>)k9s^{@1V#i@0~OUMMMV_>Fuyp!bCBO0IG&g^=FQ~fUA65=H&a*bdmYj^7aQkd<6LZ<i>-9ALO2mS=x9S7ZK$ISb+nO=Hqy~XI@(A_8|-L99lf7%%(kEL$l+)~Zgm`2E_S724@Rj6`#~K}H5gSHaa8Q$sMu8~brni|3y8@x2zXq|ciUM2QoiA0I6RZoHxdUf)sm0BB&AyMLvZ@B+M|eoM%9;jw{=p!+m6E66s$n~Rm?;Y0L@VqFh^COe4hn*SfA_79oL&Xt~YmFZ|;=pYMfGCjjQ@}45!uMRMn`;l-*9>y>;h4C4r@bev@~SPN*W6z0Hg_uEQ~|!?Ci%>8ELBZ!-jyi&v?5gF&XSvY(lOPzA8>X?Bq6UX1HrjO$*E>t3wvUN9V0KYk}mcq8MqI<~>w>M+iHdY|#g;hqbIiQTx^jf#EaW_8ma)ZtV&ZdU70@7qmy1|tG~eR@A80nI?20U3`RKHmXvT?AAvUZvt?-fS~Ys{=`5=fMsN=CM$o1S3!dR8#>KvA5O?0*b<URyfa6KiqiKaa_6Bm5QD6uW<eq)W7KOPIeIVub}=F)W3rIS5W^7;$J;3T3oMvjn8HMH@Oz1>u5%)HC;#ZAYsko+K+An$>KV4H=$VFd3q#WFG}ryc72l9t76W_XRoCJ6}Psl{#J~xF+a^(X7a7syq|EA;QV9~n4d%f^HV&0I6sMe%}>6&6}N7PIw@r}IfEyo)ARhmbymtmBBlJgUfC<<`{BT4%6kal`665$y6O2HZqs+|C`>S`zJ7>HsGnnS`T14W`%1g-gr-br-8)3me+)Jg=V^CDBt)@%o(mb>*D2*2S9^Q|UE63w6|?*6`3gKg;-c&1LT5ZLNXJlJd|UfqT;8M(BxjddZ*aP67Evl3rB0(fe=Rn-^7oKM>MgTo)CpM5^Xr&payvL)H@^$b#`boDP@Lbpac7DqyK#LDu?Sb;aCI8)`HdSeS9veOYEW;J{UUsAieq#`_rfY<qz>gJ-j=$r)eSC)545@ujQadGtZ$dd^ESM)VP?W(j$G3Yn`-5uTIC_RR=&OB|NRGn$M|I"""
raw=zlib.decompress(base64.b85decode(blob))
assert sha256(raw).hexdigest()=="451971fd3245aec9ceb85af3c46fc8184153f69da0f002c58dffc88d3a3d7d47"
catalog=json.loads(raw)
assert len({tuple(c) for c,_ in catalog})==len(catalog)==418

@cache
def transpose(a):
    return tuple(sum(v>=j for v in a) for j in range(1,max(a,default=0)+1))

@cache
def chains(a,c,degrees):
    if not degrees: return int(a==c)
    d=degrees[-1]
    if len(degrees)==1:
        return int(sum(c)-sum(a)==d and all(x>=y>=z for x,y,z in zip(c,a,c[1:]+(0,))))
    ranges=[range(max(x,nxt),y+1) for x,y,nxt in zip(a,c,c[1:]+(0,))]
    return sum(chains(a,v,degrees[:-1]) for v in product(*ranges) if sum(v)==sum(c)-d)

@cache
def jt(b):
    ans=Counter()
    for perm in permutations(range(len(b))):
        deg=tuple(b[i]-i+p for i,p in enumerate(perm))
        if min(deg,default=0)<0: continue
        sign=(-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
        ans[tuple(sorted(filter(None,deg)))]+=sign
    return tuple((d,s) for d,s in ans.items() if s)

def coeff(a,b,c):
    if any(x>y or z>y for x,z,y in zip(a,b,c)): return 0
    if len(c)>4:
        a,b,c=map(transpose,(a,b,c))
    a=a+(0,)*(len(c)-len(a))
    b=tuple(filter(None,b))
    return sum(sign*chains(a,c,degs) for degs,sign in jt(b))

H=[]
for r in range(1,8):
    S=list(combinations(range(8),r))
    shapes={s:tuple(x-i for i,x in reversed(list(enumerate(s)))) for s in S}
    masks={s:sum(1<<j for j in s) for s in S}
    area=defaultdict(list)
    for s in S: area[sum(shapes[s])].append(s)
    for i,j in product(S,repeat=2):
        for k in area[sum(shapes[i])+sum(shapes[j])]:
            if coeff(shapes[i],shapes[j],shapes[k])==1:
                H.append((masks[i],masks[j],masks[k]))
H.sort(key=lambda t:(t[0].bit_count(),t))
ids={h:i for i,h in enumerate(H)}
assert len(H)==8499
def parts(m):
    return tuple(i+1 for i in range(8) if m>>i&1)

# D is the numerator of the slack's variable part in adjacent gap
# coordinates; the leading entries of lambda,mu,nu are 0,0,-1.
def D(h):
    return tuple(s*sum(j>i+1 for j in parts(m)) for m,s in zip(h,(-1,-1,1))
                 for i in range(7))
trace=D((255,)*3)
forms=[]
for h in H:
    r=h[0].bit_count()
    row=D(h)
    if r>4: row=tuple(x-y for x,y in zip(row,trace))
    forms.append((row,(1 if r in (1,7) else 2)-r+8*(r>4)))
stats=Counter(); margins=Counter(); coeffs=Counter(); types=Counter(); example=None
for cell,cert in catalog:
    a,b,c,unit,*ys=cell
    corners=[p for p in range(7) if a>>p&1]
    target=[]; forbid=set()
    for p,y in zip(corners,ys):
        for j in range(7-p,8):
            h=tuple(255^(1<<i) for i in (p+1,j,p+j-6))
            if j==y: target.append(ids[h])
            else: forbid.add(ids[h])
    mins=[int((m>>j)&1) for m in (a,b,c) for j in range(7)]
    for p in corners:
        if p and not (unit>>p&1): mins[p]+=1
    free=[j for j,v in enumerate(mins) if v and not (j<7 and unit>>j&1)]
    accum=[0]*21; rhs=0; rowtypes=[]; terms=[]
    for i,v in cert:
        assert type(v) is int and v>0
        coeffs[v]+=1
        if i<len(H):
            row,b0=forms[i]; b0+=i in forbid
            r=H[i][0].bit_count(); rowtypes.append(str(r))
            terms.append((v,"lower bound",tuple(map(parts,H[i])),1 if r in (1,7) and i not in forbid else 2))
        elif i<len(H)+2:
            sg=1 if i==len(H) else -1
            row=tuple(sg*x for x in trace); b0=-8*sg
            rowtypes.append("trace"); terms.append((v,"trace",sg))
        else:
            t=target[i-len(H)-2]; row,b0=forms[t]
            row=tuple(-x for x in row); b0=-b0
            rowtypes.append("tie"); terms.append((v,"tie upper bound, omitted rows",tuple(parts(255^m)[0] for m in H[t]),1))
        rhs+=v*b0
        for j,x in enumerate(row): accum[j]+=v*x
    margin=rhs-sum(x*y for x,y in zip(accum,mins))
    assert margin>0 and all(accum[j]<=0 for j in free),(cell,cert,margin)
    stats[len(cert)]+=1; margins[margin]+=1; types[tuple(sorted(rowtypes))]+=1
    if example is None and len(cert)==2 and len(ys)==2 and ys.count(0)==1:
        example=(cell,terms,margin,[(j+1,accum[j]) for j in free if accum[j]])
print("independent Horn counts",sorted(Counter(h[0].bit_count() for h in H).items()))
print("replayed certificates",sorted(stats.items()),"contradiction margins",sorted(margins.items()))
print("integer multipliers",sorted(coeffs.items()),"most common row combinations",types.most_common(6))
print("one two-row certificate (all partition row indices one-based)",example)
```
