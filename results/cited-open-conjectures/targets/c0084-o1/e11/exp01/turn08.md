```python
from itertools import product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
import base64,zlib,shutil

encoded=b'''c-oCrZI9YG5dNND;g5D0uE2g{>(ecZfC}jfRX?<fqRNRK5+F`CFSl@2|ND*Yz=lPt4y4#)d!Ctj=EX~@A}2|!<EAK%HOca_s2Xyt+8?oqQ{{c)bPOZ>kJ%%6;&f=F2P@6Yl@W(V`s^MKAB^Zpm5}@&x`LKXJ%T?05yT+*>XDq_%v*a{siv(o5&mfq`Dci6mHyc&=cv5CS5}a~4pP3p1yBgE1K}sQrU;}EXoqWpYia>AjqcpzHC*^|82ND@Px=ku8Gd5?2*2?bJoprPNl}p%B9Vo|G4j&L^a*Aiw)w5Ob$`jOCs{()L>G-yCW}8rSt>2*nt4gaf3BvP1<Sy~E8XU*5{;q@_RGr~9t24ibd-el<=P^-y>lt_c1m+fF;#%CKZgvcNgVE<diz<(Tzcw8m9&Mr^Bc2*w6>1~iGe*wte_69#4(YJAPs?{z*wKC(;$ZPKtkT&eXtKLa8s1DgcOkF4*LcKYvvY&`u48GJ2A*~L*tJl29e!L+%jhH%Mi7l=W!~khPFM&_nqU;%KpZRVW@=7dtTqNwdJNZHdw>o;JZQCqWZ))vEhQ@v70>RnWp%V{W+SFs8Zr!FH`O^v;||IA#=|#e;0J$0D67Pf?@32(8T;~!vAi!bKH7gFsayDHicv6uz*hN_o4evx}+YJ-u-W8I?HvNQxVlP!;lXcFK%MoNcQ2wc*456JQ)7II3uzZN2;OMO<dz}fEk#WSGS${gdO>eJv760?&+G>IAD~dKd&g(g0^jRjSA!GmG&>@&3V(7M@8K?7bkkv53+t6^x$;ed2g{tHf~$_X_ho}gT?Fuz@%b%)a36%t7+%?g+MO*;W+DufuU;epDjAgV9y*s|7IoCHEcRN`vOa41KZ!2A=}H<_U>wPZ#fsGi5(0m^ZvSyX=)U^;M%gJuWu$_Ik&ApVpm`@BbYy)02^3EBaH3)nrn4xXl(<lO-Pl{J4GLufwIMA$Hps;4ffH>uU#<}N6D@2w+D}8+0BvrNGvy~W4goT!w7DUEQ3iHhF~l9=42U6Cpf-bR?|24#+UNP^ZecHk%F6Q8G#s1&?6ajVuYf7@YT6}omxYQ%0n65Hi`4vuw|Hdxg?9IW38@bA%&j}WaRIyg9pIMxRk{U`18*37jyQNdH(@a^%*G'''
exec(zlib.decompress(base64.b85decode(encoded)))
print("native compilers:",[(s,shutil.which(s)) for s in ("g++","clang++","gcc")])
def dot(x,y): return sum(i*j for i,j in zip(x,y))
dirs=((2,-3),(1,-2),(1,-1),(1,-3),(1,0),(0,1))
U=(1,0,1,0); V=(0,1,0,1); X=(0,2,1,0); Y=(2,0,0,3)
def slack(n,v):
    a,b,c,d=v; i,j=ns[n]
    return D[0][n]*a+D[1][n]*b-i*c-j*d
end=[]
for dx,dy in dirs:
    for s in (1,-1):
        end.append([(i,t) for i,(x,y) in enumerate(ns) if (t:=s*(dx*x+dy*y))>0])
def slopes(ray):
    return [min(Q(slack(i,ray),t) for i,t in opt) for opt in end]
for v in (U,V,X,Y,(1,0,0,0),(0,1,0,0)):
    z=slopes(v)
    print("ray",v,"signed endpoints:",list(map(str,z)),"integral guaranteed gain over top length:",
          sum(int(q//1) for q in z)-10*v[0]-6*v[1])
    if v in (U,V,X,Y): assert all(q.denominator==1 for q in z) and sum(z)==10*v[0]+6*v[1]

# Sharpen the all-residue inner-polygon bound on the actual translation,
# stratified by the capped TOP chart. All numbers used below are extrema of
# the certified support tables, not inferred from a bounded Bruhat ball.
loss={}; elloff={}; ff={}
for h in range(12):
    c,d=mv(F[h],(1,1)); ff[h]=(int(c<0),int(d<0))
for i,j in product(range(3),repeat=2):
    K=[0]*12; absent=False
    for p,h in product(range(12),repeat=2):
        a,b=i+ff[h][0],j+ff[h][1]; w=top(p,h,i,j)
        elloff[p,h]=leng(w)-10*a-6*b
        for t in supp(w):
            if t is None: absent=True; continue
            for n,k in enumerate(t):
                l=D[0][n]*a+D[1][n]*b-k
                assert l>=0
                K[n]=max(K[n],l)
    loss[i,j]=(max(K),absent)
print("maximum support loss, absent residue possible:",loss)
print("actual-translation length offsets:",dict(sorted(Counter(elloff.values()).items())))

# Every dominant pair lies in one of the following five sectors. Interior
# depth coordinates i,j move only the top. All remaining axes are zero-
# homogeneous-defect directions; on each sector every signed endpoint has
# a simultaneous minimizing facet on ALL of its unbounded axes.
for rays in ((U,V),(U,V,X),(U,V,Y)):
    for opt in end:
        assert any(all(Q(slack(i,r),t)==min(Q(slack(n,r),m) for n,m in opt)
                       for r in rays) for i,t in opt)
print("common affine endpoint slopes on all three sector types: verified")

# Eliminate large depth, uniformly for arbitrary nuisance parameters.
# Remove one short-axis top translation or two long-axis translations. If
# the smaller top still contains x on every residue polygon, each family
# is nonempty there (k=0 works in line coordinates based at x). Minkowski
# addition of the support increments extends both integer endpoints. A
# strictly larger degree increment than length increment excludes q=0.
gain={}
for da,db in ((1,0),(0,1),(0,2),(2,0)):
    v=(da,db,0,0)
    gain[da,db]=sum(q.numerator//q.denominator for q in slopes(v))-10*da-6*db
print("strict growth increments:",gain)
def exclude(base,da,db):
    a,b,c,d=base
    if gain[da,db]<=0 or a<da or b<db: return False
    # Check every top cap possible under nonnegative U,V,X or Y increments.
    # Require the incremented parameter to already be on the linear tail.
    for h in range(12):
        ia=a-da-ff[h][0]; jb=b-db-ff[h][1]
        if (da and ia<2) or (db and jb<2): return False
        for i,j in product(range(max(0,min(2,ia)),3),range(max(0,min(2,jb)),3)):
            L,absent=loss[i,j]
            if absent or min(slack(n,(a-da,b-db,c,d)) for n in range(12))<L:
                return False
    return True
def isdeep(base):
    return any(exclude(base,*key) for key in gain)
bases=[]
for i in range(10):
    for j in range(12):
        v=(i,j,0,0)
        if not isdeep(v): bases.append(("center",v,(U,V)))
        assert (i<9 and j<11) or isdeep(v)
for t in range(14):
    v=(0,t,0,0)
    if not isdeep(v): bases.append(("short-wall",v,(U,V,X)))
    assert t<13 or isdeep(v)
    for r in range(3):
        v=(t+(2*r+2)//3,0,0,r)
        if not isdeep(v): bases.append(("long-wall"+str(r),v,(U,V,Y)))
        assert t<13 or isdeep(v)
print("finite potentially regular depth bases:",len(bases))
for tag in sorted({s for s,v,rs in bases}):
    print(tag,[v for s,v,rs in bases if s==tag])

# For upward vertices within four length steps of x, spherical dominance
# and length bound their displacement in dominant coordinates. Evaluate
# universal saturation caps: beyond such a cap shortening the axis by one
# changes neither the membership test nor regularity of ANY of these
# vertices. In the signed endpoint minimum, discard a nonminimal-slope
# facet once a common minimizing facet always beats it.
emax=max(elloff.values())-min(elloff.values())
shifts={(2*m-n,2*n-3*m) for m in range(20) for n in range(20)
        if 2*(m+n)<=4+emax}
print("length-offset range width and possible 4-step shifts:",emax,len(shifts),sorted(shifts))
from math import ceil
@lru_cache(None)
def raydata(rs):
    return [([int(min(Q(slack(i,r),t) for i,t in opt)) for r in rs],
             [(i,t) for i,t in opt if all(Q(slack(i,r),t)==min(Q(slack(n,r),m) for n,m in opt)
                                          for r in rs)])
            for opt in end]
def caps(v,rs,shs):
    caps=[1]*len(rs)
    for dc,dd in shs:
        a,b,c,d=v; w=(a,b,c+dc,d+dd)
        for k,r in enumerate(rs):
            # Top cap stability, bottom chamber membership, and all facet
            # tests, including facets parallel to a reflection family.
            for val,inc,lb in zip(w,r,(3,3,1,1)):
                if inc>0: caps[k]=max(caps[k],ceil(Q(lb-val,inc)))
            for n in range(12):
                inc=slack(n,r)
                assert inc>=0
                if inc: caps[k]=max(caps[k],ceil(Q(6-slack(n,w),inc)))
        for opt,(sl,common) in zip(end,raydata(rs)):
            upper=min(Q(slack(i,w),t) for i,t in common)
            for i,t in opt:
                low=Q(slack(i,w)-6,t)
                for k,r in enumerate(rs):
                    diff=Q(slack(i,r),t)-sl[k]
                    if diff>0: caps[k]=max(caps[k],ceil((upper-low)/diff))
    return tuple(caps)
for shs in (frozenset({(0,0)}),frozenset(shifts)):
    ranges={}; grid=0
    for tag,v,rs in bases:
        cc=caps(v,rs,shs)
        ranges[tag]=tuple(map(max,zip(ranges.get(tag,cc),cc)))
        from math import prod
        grid+=prod(n+1 for n in cc)
    print("shifts:",len(shs),"maximum facet-selection caps by sector:",ranges,
          "grid points before state and interval pruning:",grid,flush=True)
```
