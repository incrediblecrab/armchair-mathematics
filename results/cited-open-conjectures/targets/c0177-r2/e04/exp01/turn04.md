```python
from itertools import product, combinations
from functools import reduce
from operator import and_
import base64, json, zlib
import networkx as nx
from pysat.solvers import Glucose3

payload = r"""c-p;HTap_w2)vL!B;K6G<@;YF4U+BgW)tt%maD88&;Z>u((QJeV~%wnJjZPrhm2TBqpj9|@3u*@AMk-`J>Ku*c3V4&48&VYm+&A-vmu5sDMSQ=Mn(C?uWL#h=1@Xln`$RXFwseYB%Pwn87?%0V=RhGO=~VkSQaC^<Kyj7M7BueV&v+b$wsf*^*(6aV$oxV@rvPWwj=!8v!5*04qx!DmCxWyt8CiLpb!V<$*W$3{b4)HPxi3;Oc0=UU{lO^QbbJ=TEm2Wc$VVU*+o#CfPwZ!+8{0dC%}j+=n4T{n}2n<XB?)8UoGH{??9Eo_*T~%LBX4gHW%4488s%YU81X=is2}b{?-6K;*pdBo$x~rf$q{&E#%=SxWpLavB?m;Gy~-<UR)+E7-mvAA0jFNT~)+Gx*dx=5CMy09~QK59OI_-i$BHx?eBN!_$()v6kU~TGSq(<KpT0jSI0}V?`}1IbHBC!yXBc~%UHnnnuf6(;S;ea$;+Y|XqKW2wFAQNs+&q_#*}TU5@_uf_P{gC_-kbJuozN-@EteuEHz>r+#`xKRy3fuh@C7b#K`JQ@vLr@3R`q%f-1>1lML%jiP=l2p=Qh+%19C%9TRUQY{<KJusQ%lAR;48l*LL%gj0fSRw96GVlTqBgQv=ch?_QXs0x$wM6!>UJd~M(F~?lZD+(tZ6iwY1zBUR8w*vz+2sIO^yTHH%?k$ajNineK07iJ@SSiQ^9Q!cZ7~X;C0|@u&=unA9?)J~!{wfU|EJ4c(Fr1k+JKgwdSf;Z)aMZXyapdj>=04sv|5&=J|GVEUMn(Dg<f>;Iey~8O1qStQNkV9|e*!M+V54f%%fZUkz?`v9jXItzA;A;bPdmbt?W8{ch(eElDH1;HfrZXxw*L!WqS`)yp84vASvZ)hh@<ti@NqTF@xi@+Und0Qc?a)Fo47a<dWW@--DBwIj~nLoUV))A(7xQWZr(K=34djocHT}Aef^_|x_9^|L4LgP^YY{Yr-Uu~WhO3V-2VW;xcoN"""
records = json.loads(zlib.decompress(base64.b85decode(payload)))
S = (1,1,2,3)
P = [p for p in product(*(range(s+1) for s in S)) if p.count(0)==1]
N = len(P)
seam = tuple(sum(1<<j for j,q in enumerate(P) if all(x+y+1>s for x,y,s in zip(p,q,S))) for p in P)

def compose(r,t):
    out = []
    for row in r:
        m = 0
        while row:
            bit = row & -row
            m |= t[bit.bit_length()-1]
            row -= bit
        out.append(m)
    return tuple(out)

gens = {compose(r,seam) for _,_,r in records}
powers = {tuple(1<<i for i in range(N))}
common = (1<<N)-1
for k in (1,2,3):
    powers = {compose(r,g) for r in powers for g in gens}
    mask = reduce(and_, (sum((1<<i) & row for i,row in enumerate(r)) for r in powers))
    if k>=2:
        common &= mask
    print("length, distinct products, common diagonal profiles:",
          k,len(powers),[p for i,p in enumerate(P) if mask>>i&1])
print("common profiles allowing arbitrary concatenations of length-2 and length-3 blocks:",
      [p for i,p in enumerate(P) if common>>i&1])

# Check the tight case without using the transfer tables: SAT and distances
# both use the fully assembled ring. Fix the first left profile if possible.
h = nx.petersen_graph()
h.remove_edge(0,1)
dh = nx.single_source_shortest_path_length(h,0)
for k in (2,3):
    g = nx.Graph()
    for b in range(k):
        g.add_edges_from((10*b+x,10*b+y) for x,y in h.edges())
        g.add_edge(10*b+1, 10*((b+1)%k))
    D = dict(nx.all_pairs_shortest_path_length(g))
    def var(x,c):
        return 1+4*x+c
    cnf = []
    for x in sorted(g):
        v = [var(x,c) for c in range(4)]
        cnf.append(v)
        cnf.extend([-a,-b] for a,b in combinations(v,2))
        for y in range(x):
            cnf.extend([-var(x,c),-var(y,c)] for c,s in enumerate(S) if D[x][y]<=s)
    if common:
        p = P[(common & -common).bit_length()-1]
        for c,d in enumerate(p):
            cnf.extend([-var(x,c)] for x in h if dh[x]<d)
            if d<S[c]:
                cnf.append([var(x,c) for x in h if dh[x]==d])
    with Glucose3(bootstrap_with=cnf) as sl:
        assert sl.solve()
        model = set(sl.get_model())
    col = [next(c for c in range(4) if var(x,c) in model) for x in range(len(g))]
    mins = [min((D[x][y] for x,y in combinations(range(len(g)),2) if col[x]==col[y]==c),
                default=float("inf")) for c in range(4)]
    assert all(m>s for m,s in zip(mins,S))
    print("Petersen ring size, colouring by lobe (networkx vertex order 0..9), intact minimum distances:",
          k, " ".join("".join(map(str,col[10*b:10*b+10])) for b in range(k)), mins)
```
