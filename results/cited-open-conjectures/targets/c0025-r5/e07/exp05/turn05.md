```python
from collections import Counter
from fractions import Fraction
from math import lcm, prod

# Rebuild the fusion certificate independently of the search's files and RNG.
# A block lists images of the F4-coordinate unit vectors, in binary base 4.
linear = """
A 1
B 2
C 3
D 12 2
E 12 3
G 41 26 59
H 8 16 1
I 46 61 58
J 39 42 45
K 46 22 37
L 199 212 178 23
M 152 26 146 207
N 25 31 128 61
Q 198 16 69 135
R 788 503 527 716 1019
S 270 927 525 682 437
T 617 269 835 981 530
U 918 438 889 1021 405
V 437 243 59 745 563
W 639 742 812 263 324
X 736 976 928 2 8
Y 853 135 147 449 982
Z 379 69 460 878 84
a 679 2019 152 2563 3475 727
b 2199 351 1916 2597 4082 1870
c 1038 4024 2034 4072 3832 1022
d 2961 4004 1768 3832 79 2837
e 305 621 3189 2702 4018 656
f 2341 2879 908 74 449 3887
g 661 598 2950 1649 767 3112
n 2224 1777 2442 2622 3243 97
"""
anti = """
A 1
B 4 3
C 8 2
D 27 30 63
F 54 116 147 70
G 70 32 73 79
H 79 53 216 210
J 510 388 705 880 361
L 426 1808 1119 3259 1861 3262
M 1713 880 990 1147 273 2895
N 3580 2219 108 1200 2505 1333
O 39 1671 164 2638 241 3785
"""
tables = {
3: """25920:AAA 576:AD 54:ABB 108:AAB 648:BBB,BBC 48:K 18:AE
36:BD,CD 72:BE,CE 9:G,H 12:I,J""",
4: """174182400:AAAA 3072:~AAAA 46080:DD 110592:AAD 648:AABB
1944:ABBB 77760:AAAB,BBBB,BBBC 192:Q 4608:AK 300:L 24:~AAB
72:DE 216:AAE,ABE,BBD,BCD 288:EE 1728:ABD,BBE,BCE 32:~AD
27:AG,BG,BH 20:~G 24:M 36:AI 144:BI,BJ,BK 15:N""",
5: """25015379558400:AAAAA 35389440:ADD 1274019840:AAAD 23328:AABBB
233280:ABBBB 466560:AAABB 41057280:BBBBB,BBBBC 522547200:AAAAB
9216:AQ 147456:DK 884736:AAK 900:AL 864:AEE,BDE,CDE 2592:AABE
3456:ADE 5184:ABBE 7776:BBBD,BBCD 10368:ABBD 13824:BEE,CEE
138240:BDD,CDD 155520:AAAE 248832:BBBE,BBCE 331776:AABD
768:Y 81:ABG 162:BBG,BBH 324:AAG 33:U,Z 72:AM 144:DI,DJ
288:BM,CM,EK 432:AAI,ABI 576:BQ,CQ 864:BBK 1152:EI,EJ
3456:BBI,BBJ 13824:ABK 45:AN,BN,CN 900:BL,CL 54:EG,EH
108:DG,DH 48:V,X 33:R,S,T,W""",
6: """50027557148216524800:AAAAAA 754974720:~AAAAAA 47563407360:DDD,~CCC
108716359680:AADD 136982613196800:AAAAD 2799360:AABBBB 16796160:AAABBB
123171840:ABBBBB 3135283200:AAAABB 82771476480:BBBBBB,BBBBBC
75046138675200:AAAAAB 196608:~AAH 589824:DQ,~CH 1769472:AAQ
2359296:KK 226492416:ADK 10192158720:AAAK 10800:AAL 1152:~AABB
3456:DEE,~BBC 10368:AAEE 18432:~AAAAB 20736:BBDE,BCDE 41472:ABDE,ABEE
62208:AABBE 276480:DDE,~BCC 331776:EEE,~BBB 373248:ABBBD 663552:AADE
746496:ABBBE 829440:BBDD,BCDD 933120:BBBBD,BBBCD 1327104:BBEE,BCEE
1866240:AAABE 1990656:AABBD 106168320:ABDD 119439360:BBBBE,BBBCE
1045094400:AAAAE 3822059520:AAABD 3528:b 1024:~DD 3072:n,~O
24576:~AAAD 73728:AY 486:ABBG 972:AABG 4536:GG,GH 5832:BBBG,BBBH
233280:AAAG 80:~AAG 240:~CG 3600:DL 99:AU 96:~AAF 288:DM,~CF
576:IK 864:AAM,ABM 1152:EQ,~BH 1728:BDI,BDJ 2304:EM,~BF
3456:AEI,BBQ,BCQ,BEK 4608:II,IJ 5184:AABI 6912:ADI,BBM,BCM
10368:ABBI 27648:ABQ,AEK 31104:BBBK 55296:BEI,BEJ 82944:ABBK
311040:AAAI 442368:BDK 497664:BBBI,BBBJ 2654208:AABK 56:~L
135:ABN 270:BBN,BCN 540:AAN 2700:ABL 5400:BBL,BCL 128:~AJ
72:e,~N 162:AEG 324:BDG,BDH 648:BEG,BEH 5184:ADG 63:d
96:g,~M 144:AV 192:~ABD 576:BV,BX 2304:BY 90:EN 120:~BG
180:DN 1800:EL 99:AR,AS,BR,BS,BT,BU,BW,BZ 108:GI,GJ 432:GK 63:a,c,f"""
}

def blocks(text):
    return {k: list(map(int,v)) for k,*v in (line.split() for line in text.strip().splitlines())}

def J(x,m):
    t=(4**m-1)//3
    a,b=x&t,(x>>1)&t
    return b|((a^b)<<1)

def rank(xs):
    p={}
    for x in xs:
        while x and x.bit_length() in p: x^=p[x.bit_length()]
        if x: p[x.bit_length()]=x
    return len(p)

def Q(x,m):
    return (((x|(x>>1))&((4**m-1)//3)).bit_count() & 1)

def build(word,m):
    twist = word.startswith("~")
    cols = []
    for k in word.lstrip("~"):
        block = dictionaries[twist][k]
        shift=len(cols)
        for x in block:
            y=J(x,len(block))
            cols.extend([x<<shift,(x^y if twist else y)<<shift])
    assert len(cols)==2*m
    h=[0]
    for c in cols: h.extend([z^c for z in h])
    assert rank(cols)==2*m and rank((1<<i)^c for i,c in enumerate(cols))%2==0
    assert all(Q(v,m)==Q(h[v],m) and h[J(v,m)]==(J(h[v],m)^(h[v] if twist else 0))
               for v in range(len(h)))
    order=1
    for i in range(2*m):
        x=h[1<<i]; t=1
        while x!=1<<i: x=h[x]; t+=1
        order=lcm(order,t)
    return order

dictionaries=[blocks(linear),blocks(anti)]
knownD=[10854,97577136,14183783437824,31192973817015637440]
for m,tab in tables.items():
    u=2**(m*(m-1)//2)*prod(2**i-(-1)**i for i in range(1,m+1))
    g=2**(m*(m-1))*(2**m-(-1)**m)*prod(4**i-1 for i in range(1,m))
    rows={}
    for entry in tab.split():
        sc,words=entry.split(":")
        for w in words.split(","):
            assert w not in rows
            o=build(w,m); c=int(sc)
            assert c%o==0 and g%c==0
            rows[w]=(o,c)
    D=g-sum(g//c for _,c in rows.values())
    assert D==knownD[m-3]
    print("m |G| |H| degree linear-image new-antilinear-image D delta signed-gap")
    print(m,g,u*(1+(m%2==0)),g//(u*(1+(m%2==0))),
          sum(not w.startswith("~") for w in rows),sum(w.startswith("~") for w in rows),
          D,Fraction(D,g),325*D-89*g)
    print("order histogram",sorted(Counter(o for o,_ in rows.values()).items()))
```
