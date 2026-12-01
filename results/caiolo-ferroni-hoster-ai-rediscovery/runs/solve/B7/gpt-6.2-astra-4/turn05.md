```python
import base64,zlib
exec(zlib.decompress(base64.b85decode("""c-n<lOON6>5WeSEWKY<^bQ6vNueQ6jqfsAL9J)tH5gLUMAcQ!<ap+Ng{Z`p|!|rfswOwDmzIr&;L1w9aC`G8U>{8fqnrBkk7g_!cgYXntS{`PXOBAX&6D{H`D}{=rk*9$=HG(ipcjh(*`M_!}vwayVOIzlx5AshYB5LiUgZ)Y*^<<<<DQq%%oiJ(cKZ#_bl_1KF54Pl7*qOBDYGFs0A_A39PywV?T7%N{Ua14G5qve^m*0V3df*Lls)Bl!4L?<If4j7Ie6EiNh^Mk+VONEbH<t=8N#!rLXt?s{Th1q&i81e2TiU_#2N-2AuM=-K<;r)r0|4rIs(1?WJQ91Ns8y@&dbh7+M_a)q5=0erwP><b1$fY&3KPaFnHzLlg3W{#WlGR{mjxJMs?0ADDWI&;9<5Tt%m=BUW?thGDpY}L<FIP)yC9J2=DKP#u7y~4G%!Ydju4AG#7B$x(4;dt%IpK{S(&KcNyq}37T5tAg$F)JG0^D;m_7>8Q!u0!ujz`rjo&p1r^ubY$Ihv-B7-4mK+s8KO#%=P?bA`T?-SOy)`qLYe*@C5>;}^o{o)_8jJg6Kd7RHXvSXo$L3YubvmJ;%HYh5%I94^2>xq^iiJW&MvewY4+ho>;`Zi&;q>GALf0=cH;a+!8v!vy^rewb2$%@OyyqTtir?DUjle5HlDfx}N?V!a-mkh))B1vz4N{3$^hsaq>XYTT5PVv-*Q$N)5`T5q5D=bw3Og5IXoJr_jZ?SE{OnOWbg2TdG%4kn4J8?CTnGBOv2WUlEK4^I~oIr(PjUr97XG9}EA0l;&--FjZ@EUm3lfvo(=)+j!Wzz9@<p^1}7G4NejTvqe>Y$yO%aR#3!PrnYfQDBSpoSE@emzDcY<j+x_U+GH*sUeUg^NdT*6e}@EszGk$Q+`<Wks23oD%<s$`6;T9yOMtst&GX@d(kNc1*M=1-1cK_!}759o<fO>Ilp1;wFXnUJA{SVkX}9{xPVdhB!lD=3$WM0)h3r39F)02{2Jq8t;w!JRmmQ9Or`m!9mFjGofNpMt4BLp`syEP)!GmOhRzs)VlN`KLOJPsN!62CI&!HIA{kX&1&fX3jZC5Jmc;H0>|{d_2?^cdpzK7ShxfW66jh$$cfcUI{8ztvD@!z5B-Zq-f#`Go35+XzOXWg;bHs{T*~NgDKkm3e6a88N8$-ScG7~-!J_;2om6!_q<#nc+o0P7E~5<pn6<`X>q4QSvdfeHU$*Nm>AFVt>b&PLjZ0f*Uq&|p-T!2)+i!zDV<93UQKpd$R74>3fPytx_t}?!*8GO8S`i-wCqNrC$$sqZ&K6i0x%}dxgEsEs=uPvUdM7`gqU*2!#o^!_2FRc&;MK8DoS%FTSB8GT4xAs%@xFeC=7Z*BUesfdrUA+8u=gC__Z%OSBYf<&^*HyUcz#|CCivKVg5|*83}+~G^rqg=7Ea90ut`iNW44ZzK4`F`i7UKB0c=g<2J88xyX|Lvzx?)ncwzkuc|T7F""")))
import random, time, numpy as np
rng=random.Random(301);start=time.time();best=(1,None);tested=0
def base(r,q):
    return rng.choice([P(r,q),A(r,q),U(r,r+rng.choice([2,10,100,10**5])),B(r)])
def measure(g):
    res=np.roots([c/g[0] for c in g[::-1]])
    if max(abs(x.imag/x.real) for x in res)>1e-6:return -1
    s=sorted(abs(x) for x in res)
    return min((v-u)/(u+v) for u,v in zip(s,s[1:]))
for i in range(16000):
    d=rng.randrange(5,14);q=rng.choice([2,3,7,31,1024,65537])
    if i%3==0:
        c=rng.randrange(0,d-1);arms=[1,1]
        for j in range(d-c-2): 
            if rng.random()<.25:arms.append(1)
            else:arms[rng.randrange(len(arms))]+=1
        z=J(c,arms,q)
    else:z=base(rng.randint(1,d),q)
    while z[1]<d:
        if rng.random()<.4:z=C(z,q,rng.random()<.5)
        else:z=X(z,base(rng.randint(1,min(6,d+2-z[1])),rng.choice([2,5,31,1024,65537])))
        if z[1]>2 and rng.random()<.3:z=T(z,rng.randrange(max(2,z[1]-3),z[1]+1))
    z=T(z,d)
    p=FH(z)[1];g=gamma(p); gap=measure(g); tested+=1
    if gap<best[0]:best=gap,(z,g)
    if gap<0:
        import sympy as sp
        f=sp.Poly.from_list(list(g[::-1]),sp.Symbol('t')); ok=all(b.count_roots(-sp.oo,0)==b.degree() for b,k in f.sqf_list()[1])
        if not ok:print("CANDIDATE",z,p,g,flush=True);break
    if i%100==99:clear()
    if time.time()-start>155:break
print("tested",tested,"best",best,flush=True)
```
