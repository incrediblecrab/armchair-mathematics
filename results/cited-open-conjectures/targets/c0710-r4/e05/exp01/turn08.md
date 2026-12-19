```python
from base64 import b85decode, b85encode
from zlib import decompress, compress
from itertools import combinations
from math import gcd, isqrt, comb
from collections import Counter
from time import monotonic

start=monotonic()
sym=b85decode(b"""_hql~zO8U;IbECA*9tc!;r}&jeS@MZ3*3B$pL$Lv8l=CV1twi+$pIi>xWMg2p?GBS`>ZY)lvH*k=ZldoXSQE6RVe;nFu`t!7e;^qyvZWo7(-JlIh4NwC2+tXW45+pB+MpHC2IULYn>kJ_p=A^5obV?$8tcRuWTBOwR;V;GJIStpOtE`<x2281_=VIuL#tL1`0Wqz&|Z}AeYhw6IOZEjs6S<5JaCbI79%V=3_z;qgWKJIqRYltp@{;$+Ixwu<PG+Xn`6?LdnC0gb@{r1=64t2jU3p6gx#CNiY&<U@~JgTnAE~sJ&wWTqDBpp+cb~IF^i(F}5}6{LD88cp6dIiHJHmDv>~kz$;(o28i?4L6**};HezI1QRNE7=VG7LaPFk02K;^&JVnCL&7PtF))OcFTO=w7oc6EE;yk?lLQG%!4vd=a8M)=6e2KLat1*lXFy=x4t^Aejhu1-I3D0jA!;zH{V)Tl<1EsWmH`H|zzPgy<VYm0WRL;{9HZcPBw~5gQjw1k<)yqKrjpDO0}%l?gFpx<VT)Ed*<_9ykl>ORXQ3?ffNXUEHJ}oxq7bMT2`~T^fq+~JY#>AtBnnDrK>*oVEAz603IIgP3evk0<AkRchB!#-nl{IEj0lPa&4#2MMF9wcj48pQumA<(gcSoISVIyRfUyv{!U+PvaG?xTjw?|GBh;O&HYiUpZ^AX_R*OMfY79riHO$(HR;UUG28Lo#kdPXKOAb7ufY<2ZjT=cIi?|L45dl|S$OtGH!XXqRnzpwT&}9ek5r+uuOlveofVG?@srINo7Qq6I1*e80atNTpTJ3-s*#D@GJ`D""")
four=decompress(b85decode(b"""c-oay$yGx!3>@p}U~Ym6L>>iDf{!T#`tX4QC>gJ@yby@~rp=>~?ElHn;qs;ed?1VahJcbnQ1yTkoF?-%`=I&GamA(ElpIZ-5HmzKlScL9y3ZE?$?zo>0PcDzTCo`8lU`qpNx~?3D-|KBcyw#P-?T)wER*&C?>13O{g^Il34}F1lb9{vvEeofl9#)@Bo0(vv6rT#Q>KwDFW89n(baJ+v1o8D<8Z~FGV<BbRU0=wum<o7!5g6A=d3~l-7S5MT)&fy+Z+fFNGJdikBa!gPEN<8dgQQ`Ss^*@;yoT}M%K$x^~!?LHhumXrz|-Z^uHEv?H<qRS@<8#$${A&K=%VBc@?("""))
rankbytes=decompress(b85decode(b"""c-lQu2@=FG2wKGK|DRkylbJR(9-vqjs#tpAqiMUUeb50QF%piT^zlu1Y{ukIq2ox64JTpza>2=lDm0K<;-t_}bcLS7&<WC|TxM|G8w{15xCSc}g$LNZ{S&wO?O-RK8H+m}Gg>1Fbyk7&jmO){pn?A!zJVAO&|^*;HxP0iT~9GzS}LSG*x^QJo|)-_#<He;*`}#Y5^yvmI}6maQm+<FA+myWsF*5teX9*-AzoMZ){mTmH&Jt2jg;wmM$<17R4;60X8k_+0R<f"""))
def mask(S): return sum(1<<s for s in S)
def indices(m): return tuple(j for j in range(53) if m>>j&1)
def flagged(data,k): return data[k//8]>>(k%8)&1
def canon(u,v,w):
    d=gcd(gcd(u,v),w)
    u,v,w=u//d,v//d,w//d
    return min((u,v,w),(w-v,w-u,w))
def reflect(t): return (52-t[1],52-t[0])
def rep(t): return min(t,reflect(t))

allpairs=[t for t in combinations(range(2,51),2) if sum(t)<=52]
bounds=dict(zip(allpairs,rankbytes,strict=True))
certrows="""
2 5 13 36 37 41 45 50
3 5 8 14 15 35 37 39 41 42 46 48
4 6 7 14 15 16 18 24 28 38 45
5 8 10 11 13 17 24 32 36 40 46
6 16 19 22 31 33 36 42
7 13 14 17 24 31
8 12 16 22 25 27 42
9 10 14 21 31 32 34
10 16 24 27 39
11 17 26 31 33
12 13 15 18 20 23 26 27 30
13 19 21 22 24 34 36
14 15
15 16 25 31 33 36
16 17 18 19 22 32 33
17 21 23 27 28 29 34 35
18 21
19 25
20 24 25
21 22 27
22 24
23 25 26
24 26
25 27
"""
cert=set()
for line in certrows.strip().splitlines():
    i,*js=map(int,line.split())
    cert.update((i,j) for j in js)
assert len(cert)==114 and all(bounds[t]<=1 for t in cert)

ss=[(w,i,j) for w in range(5,53) for i,j in combinations(range(1,(w-1)//2+1),2)]
qs=[(u,v,w) for w in range(3,53) for u,v in combinations(range(1,w),2)
    if (u,v,w)==canon(u,v,w)]
badq={shape for k,shape in enumerate(qs) if flagged(four,k)}
forbid=set()
for k,(w,i,j) in enumerate(ss):
    if flagged(sym,k):
        m=mask((0,i,j,w-j,w-i,w))
        forbid.update(m<<t for t in range(53-w))
for w in range(3,53):
    for u,v in combinations(range(1,w),2):
        if canon(u,v,w) in badq:
            m=mask((0,u,v,w))
            forbid.update(m<<t for t in range(53-w))
assert len(forbid)==30269+7334
log_rules=set()
for S in [(0,11,14,17,32,47),(11,14,17,32,47,52),(0,1,4,14,17,32),
          (0,2,15,29,42,44),(0,1,8,44,51,52)]:
    S=tuple(j-min(S) for j in S); w=max(S)
    for shape in (S,tuple(w-j for j in S)):
        for d in range(1,52//w+1):
            m=mask(d*j for j in shape)
            log_rules.update(m<<t for t in range(53-d*w))
E=mask((0,1,51,52))
base={m&~E for m in forbid}
U=mask(range(2,51)) & ~sum(m for m in base if m.bit_count()==1)
assert indices(mask(range(2,51))^U)==(2,50)
minimal=set()
for m in sorted((m for m in base if not m&~U),key=int.bit_count):
    sub=(m-1)&m
    while sub and sub not in minimal: sub=(sub-1)&m
    if not sub: minimal.add(m)

scopes={m:m.bit_count()-1 for m in minimal}
bench=[k for k in range(53) if isqrt(1+24*k)**2==1+24*k]
caps=[0,1,2,3,3,4]+[sum(k<n for k in bench) for n in range(6,53)]
for n in range(4,53):
    for d in range(1,52//(n-1)+1):
        for t in range(53-(n-1)*d):
            w=mask(range(t,t+n*d,d))
            c=caps[n]-(w&E).bit_count()
            m=w&U
            if c<min(m.bit_count(),9): scopes[m]=min(c,scopes.get(m,9))

# Independent enumeration: bit t in B[k] means that constraint t
# has remaining capacity at most k; no indexing by pairs of choices.
inc=[0]*53
B=[0]*9
for h,(m,c) in enumerate(scopes.items()):
    for j in indices(m): inc[j]|=1<<h
    for k in range(c,9): B[k]|=1<<h
def enumerate9():
    out=[]
    def visit(prefix,avail,left,B):
        if not left:
            out.append(prefix)
            return
        while avail.bit_count()>=left:
            bit=avail&-avail; avail^=bit
            j=bit.bit_length()-1
            if B[0]&inc[j]: continue
            if left==1:
                out.append(prefix|bit)
                continue
            nxt=tuple(x|(y&inc[j]) for x,y in zip(B,B[1:]))
            bad=nxt[0]^B[0]
            cand=avail
            if bad:
                tmp=cand
                while tmp:
                    b=tmp&-tmp; tmp^=b
                    if bad&inc[b.bit_length()-1]: cand^=b
            if cand.bit_count()>=left-1: visit(prefix|bit,cand,left-1,nxt)
    visit(0,U,9,tuple(B))
    return out
allbase=enumerate9()
old=[m for m in allbase if all(((m|E)&z)!=z for z in log_rules)]
assert len(old)==356 and len(set(old))==len(old)
pairs_of=lambda m: {rep(t) for t in combinations(indices(m),2)}
cov={t:{m for m in allbase if t in pairs_of(m)} for t in cert}
removed=set.union(*cov.values())
surv=[m for m in old if m not in removed]
extras=[m for m in allbase if m not in removed and m not in old]
print("Independent enumeration without imported log rules:",len(allbase),
      "; including specified log rules:",len(old))
print("Endpoint genus-two certificates cover",len(set(old)&removed),"of",len(old),
      "; survivors",len(surv),"; extra survivors when omitting imported log rules",len(extras))
print("Coverage multiplicity per old survivor:",dict(sorted(Counter(
    len(pairs_of(m)&cert) for m in old).items())))
print("Remaining rank<=1 pairs up to reflection:",sorted(t for t in bounds if bounds[t]<=1 and t not in cert))
if surv or extras:
    for m in (surv+extras)[:30]:
        print("Residual", "old" if m in surv else "extra",indices(m|E),
              "rank<=1 pairs",sorted(t for t in pairs_of(m) if bounds[t]<=1))
    occ=Counter(t for m in surv for t in pairs_of(m))
    print("Residual pair frequencies (number of patterns up to direct/reflected pair usage, pair, rank upper)")
    print([(n,t,bounds[t]) for t,n in occ.most_common(45)])
    print("All residual nine-set masks (7-byte little endian zlib/base85):",
          b85encode(compress(b"".join(m.to_bytes(7,"little") for m in surv),9)).decode())
todo=set(old)&removed
greedy=[]
while todo:
    t=min(cert,key=lambda t:(-len(cov[t]&todo),t))
    greedy.append((t,len(cov[t]&todo)))
    todo-=cov[t]
print("Greedy subcertificate (canonical pair, newly covered nine-sets)",greedy)
print("Seconds",round(monotonic()-start,2))
```
