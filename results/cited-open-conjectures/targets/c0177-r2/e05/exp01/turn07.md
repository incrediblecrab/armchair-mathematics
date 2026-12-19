```python
import base64, zlib, itertools as it, subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3

gen85 = r"""c-oa$ZExE)5dNND!K9cWR<c*MUIv7whhQtRkHhxSa|2moY|0j;=*6?^_`mNtQj+Z~EifQasMGOy_uO;G%hfw=;!Tq%Hi<UNywvq7n_is>%QD)Z3*xA%R9Rn$syfm6Ysp40&P7>NoWEA;!o*g^bzV-dno64`Gf}3hB8nA*9nlK!rS)afm`X2=N`mlq+I{;hi%6FfZR!BO5aY>;*z0sz#t)^co6@ky$3>$zwKk7MUc`B0YA@sBXm@P#@9&7~uTJ@0qMo!-?DPGvzk52!ID5*=)85B-@3e$wpoLwt!GL+5matE+oChHnv>Hfy4nuxb)nyac?13Gw7`bBP2f^-HbU2DDw#{|Io;JGh=u<;6vMoPEvu6H9hRtNM713<lt{eEr9G;WUQ>K!osyrU&rm7FUSPAQ~HHVX$i4l$Oa~IGyAj_QTC$E{14&QP$QdzM<N*)(cy!M)4%SDTiq65iNRcv&9=_38vN#py%x^K6&t6jU=(yBGJBU3$$YF9)iIZug;q8IFCCi)cYUt~1X^Ul;Brhr|G>u-MnSH~YB$;Y2=r-^X5Y6GYFp@TyM4n2W_&;TTXMX9?0%RG1S>7E=`LF!-hon2WCT5+2NvY+PKxJ?$66reaY%|+@~DHq8si*|@3<#U<Q2COb3_%$-QK@b)K_Apoqw#f4hi<-J!t)i`xPtm4Q#GHi!QpaEuEkGf}&k!%2pXew<h^=$UQ{~;W*m}0+FyGT6g;F|Mixeo3{FIhj#<O%TNOlR@+Cm1_!~kGmpP;teecE0`Wj!0uCERM+MvB~uQL@VsQF&1F`AbV}yPZynYaByIBIcZBceI7awJ)=48xg7D@OmOcVhSp@QBK_X`7GDNP&`kycpeUUJbU)zdKk_T(DVFs&I%cSeGCkPezTSDBR@{{#~<0B02yCdY1=`js0eaqa#sp0R+|me6|2^|C{!}C+X(VFSlg33;#-3tjQzz?Yblo_<B+>&1@frP7S9Txy@|Qm&I;lmI*dh=Nc*h>S=7^jfTlfjUg7D$COd6v;l(vE>gA=H5SRFYp0W~Plq`fL8<?pC6af@ZMy`;E_lzm9khw2|K_#WL@Evc+2iUO165hVYArScVC!M3yzb8-q0x#_WC)_M#mas_eHwXz{Sy-mwVBn>b4=*pBWMUUE%X#WByC;I58G?~%>W4yuF*RX~ec%kK_WZ^ELyc$4SS)?Zs&xK^#Da2OBj=&@9zV94y}p*0L0ikNe)-+fTP}G3^njqH0m$|Tn5Ju;8@AY^jKMq;tKlZvtCCgvtEvKUEzk0@Sm`PoB9~FABgC*!h(?`}l!%D?xV?3$BTj>^KBsJ1=1ozFtJmxSBQ2h%{=0Le5odPb$<p%YpOxMyj~IfBiVA5DO1B*y4IfF_OS$8VQblWlO{1czR_<~^O7>rNoQs{@yKLL0MGcY`fxVJw3q|cg&v`t9sN-=*4D>dXjO}jcy<<?^xjiW9HI;NRsuZ%3h_*VppfnxbAdy9F2an2S9K@@reE%NHEpPAYIxi%Bnufnbb*?@7HVfzcF1!`}Rg8gWazCB2WZ{KBbMe5|W3e8Oj2yor?bw2hPjs8f@TV`HjR;r70&NpjM&p-9-^s~tFWE5@30H*i<wwgIU~Hyi*F|jDYo!V~8_c~2wnA3yAm^>%gEZE>>CHQSuK36nt~mD1#M+7ONO|}Xtbbt316DzF6!w#%EW458vh}*)Z0b~-I2-8YeWOqJ4Z|?Bl1pcHhRI<r72WUdy$mXPM{T(gV>NQq2Td5kzJG-p7psvSG<LzB3xWV~Ip2<5+x<^y<36-8h1P$ze%$pTww^jiJ4Xx-L=MK?xpwI3*Smg=!N>pfCQ9RPB7>CbVR|h;@h&J|!%TV^*zwqQa5I(R2mU&^+djD4{}o()iSk9P|0{~uzV|n8*`Kh(m#~Mb4C*%`>^lDj1*hbPAlhIRV}XBT(B)KuCB>4L3pXFU0%GnWv``Qbmh=oGNMPF*^{9A69cMB=%@g)8%(JxfG-c!5>as?@2j)33PSb5Wy}QP_>Uw3yuVuzFc_!#boog?fPPYThSiO4=19X5BsD(rnBRgo~B5i!6?)gHr^_!DTry}hTS_IGh<;7{7B)rA61>t;C!3l^r{#7_rw6>n#P}~Ns8<xFY4t;4g+m1nBiV{&hc{e{KHv#(ACF$H1)v2%_nwuc9<M>JRm1HNI{H?sv_cJRvsfA7yO<j36H@v%Ho?0#Zr>e>_fLCl0RjQ(M95b;UBcWN88n``@Ws(qxk3dn^_7&pO+usI}1+F1GCj)D#Wq3#Gp6Bgtb@ea!D+Ki"""
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"gen.cpp").write_bytes(zlib.decompress(base64.b85decode(gen85)))
    subprocess.run(["g++","-std=c++17","-O3","-o",str(p/"gen"),str(p/"gen.cpp")],check=True)
    data=subprocess.check_output([str(p/"gen")],text=True,stderr=subprocess.DEVNULL).splitlines()

rad=(1,1,2,3)
def lit(i,c): return 4*i+c+1
def formula(g):
    d=dict(nx.all_pairs_shortest_path_length(g))
    cnf=[]
    for i in g:
        cnf.append([lit(i,c) for c in range(4)])
        cnf.extend([-lit(i,c),-lit(i,k)] for c,k in it.combinations(range(4),2))
        for j,l in d[i].items():
            if i<j:cnf.extend([-lit(i,c),-lit(j,c)] for c,s in enumerate(rad) if l<=s)
    return cnf,d
def colouring(model,d):
    m=set(model)
    col=[next(c for c in range(4) if lit(i,c) in m) for i in range(len(d))]
    md=[min((d[i][j] for i,j in it.combinations(range(len(d)),2) if col[i]==col[j]==c),
            default=float("inf")) for c in range(4)]
    assert all(x>y for x,y in zip(md,rad))
    return "".join(map(str,col)),md

# Length one closes a seam within the SAME lobe. The only possible
# spurious conflict is a length-three closed walk from B to itself:
# equivalently B hits a triangle containing the restored edge.
count=Counter();arcs=Counter();actual_bad=[];false_flags=0
for line in data:
    n,*z=map(int,line.split());a=z[:n];k=z[n];hh=z[n+1:];assert k==len(hh)
    g=nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from((i,j) for i,j in it.combinations(range(n),2) if a[i]>>j&1)
    cnf,d= formula(g)
    with Glucose3(bootstrap_with=cnf) as s:
        if not s.solve():
            actual_bad.append(nx.to_graph6_bytes(g,header=False).decode().strip())
            continue
        count[n]+=1
        col,md=colouring(s.get_model(),d)
        feasible={0:True};fails=[]
        for h in hh:
            u,v=divmod(h,16)
            common=a[u]&a[v]
            block=(common|(1<<u)|(1<<v)) if common else 0
            if block not in feasible:
                feasible[block]=s.solve(assumptions=[-lit(i,3) for i in range(n) if block>>i&1])
            arcs[n]+=1
            if not feasible[block]:fails.append((u,v))
        if fails:
            false_flags+=len(fails)
            print("False length-one flags: graph6",nx.to_graph6_bytes(g,header=False).decode().strip(),
                  "arcs",fails,"intact witness",col,"distances",md)
print("Intact colourable bases",sorted(count.items()),"tested oriented reps",sum(arcs.values()),
      "false length-one flags",false_flags,"intact negatives",actual_bad)

# Recover both explicit lobes of the tight length-two product, and verify
# its exact four closing profiles without using the semigroup solver.
g=nx.from_graph6_bytes(b"YHeA@GUAo??@?@?A_???@_B???o?????D??B??o???a??CO???B??@C_")
seams=sorted((i,j) for i,j in g.edges() if i<10<=j)
assert [i for i,j in seams]==[0,1]
print("Tight ring seams:",seams)
P=[p for p in it.product(*(range(s+1) for s in rad)) if p.count(0)==1]
def transfer(g,u,v):
    cnf,d=formula(g);last=4*len(g)
    ass=[]
    for port in (u,v):
        b={}
        for c,r in enumerate(rad):
            for k in range(r):
                last+=1
                near=[lit(i,c) for i,l in d[port].items() if l<=k]
                cnf.append([-last]+near);cnf.extend([-x,last] for x in near)
                b[c,k]=last
        if port==u:
            ass.append([[s for c,l in enumerate(p) for s in
                        (([-b[c,l-1]] if l else [])+([b[c,l]] if l<rad[c] else []))] for p in P])
        else:
            ass.append([[-b[c,rad[c]-l-1] for c,l in enumerate(p) if l<rad[c]] for p in P])
    with Glucose3(bootstrap_with=cnf) as s:
        return [sum(1<<j for j in range(17) if s.solve(assumptions=row+ass[1][j])) for row in ass[0]]
lobes=[(g.subgraph(range(10)).copy(),0,1),
       (nx.relabel_nodes(g.subgraph(range(10,26)),lambda i:i-10,copy=True),
        seams[1][1]-10,seams[0][1]-10)]
ts=[]
for h,u,v in lobes:
    ts.append(transfer(h,u,v));h.add_edge(u,v)
    print("Tight base edges",sorted(tuple(sorted(e)) for e in h.edges()),"delete left,right:",u,v)
diag=[p for i,p in enumerate(P) if any(ts[0][i]>>j&1 and ts[1][j]>>i&1 for j in range(17))]
print("Tight product closing profiles:",diag)
assert len(diag)==4
d=dict(nx.all_pairs_shortest_path_length(g))
col="21301021103120320121010010"
print("Tight intact witness:",colouring([lit(i,int(c)) for i,c in enumerate(col)],d))
```
