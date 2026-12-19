```python
from itertools import product
from collections import Counter, deque
from functools import lru_cache
import base64, json, zlib

payload = r"""c-p;HTap_w2)vL!B;K6G<@;YF4U+BgW)tt%maD88&;Z>u((QJeV~%wnJjZPrhm2TBqpj9|@3u*@AMk-`J>Ku*c3V4&48&VYm+&A-vmu5sDMSQ=Mn(C?uWL#h=1@Xln`$RXFwseYB%Pwn87?%0V=RhGO=~VkSQaC^<Kyj7M7BueV&v+b$wsf*^*(6aV$oxV@rvPWwj=!8v!5*04qx!DmCxWyt8CiLpb!V<$*W$3{b4)HPxi3;Oc0=UU{lO^QbbJ=TEm2Wc$VVU*+o#CfPwZ!+8{0dC%}j+=n4T{n}2n<XB?)8UoGH{??9Eo_*T~%LBX4gHW%4488s%YU81X=is2}b{?-6K;*pdBo$x~rf$q{&E#%=SxWpLavB?m;Gy~-<UR)+E7-mvAA0jFNT~)+Gx*dx=5CMy09~QK59OI_-i$BHx?eBN!_$()v6kU~TGSq(<KpT0jSI0}V?`}1IbHBC!yXBc~%UHnnnuf6(;S;ea$;+Y|XqKW2wFAQNs+&q_#*}TU5@_uf_P{gC_-kbJuozN-@EteuEHz>r+#`xKRy3fuh@C7b#K`JQ@vLr@3R`q%f-1>1lML%jiP=l2p=Qh+%19C%9TRUQY{<KJusQ%lAR;48l*LL%gj0fSRw96GVlTqBgQv=ch?_QXs0x$wM6!>UJd~M(F~?lZD+(tZ6iwY1zBUR8w*vz+2sIO^yTHH%?k$ajNineK07iJ@SSiQ^9Q!cZ7~X;C0|@u&=unA9?)J~!{wfU|EJ4c(Fr1k+JKgwdSf;Z)aMZXyapdj>=04sv|5&=J|GVEUMn(Dg<f>;Iey~8O1qStQNkV9|e*!M+V54f%%fZUkz?`v9jXItzA;A;bPdmbt?W8{ch(eElDH1;HfrZXxw*L!WqS`)yp84vASvZ)hh@<ti@NqTF@xi@+Und0Qc?a)Fo47a<dWW@--DBwIj~nLoUV))A(7xQWZr(K=34djocHT}Aef^_|x_9^|L4LgP^YY{Yr-Uu~WhO3V-2VW;xcoN"""
records = json.loads(zlib.decompress(base64.b85decode(payload)))
S = (1,1,2,3)
P = [p for p in product(*(range(s+1) for s in S)) if p.count(0) == 1]
n = len(P)
assert (n, len(records), sum(m for _,m,_ in records)) == (17,24,708)

seam = tuple(sum(1<<j for j,q in enumerate(P)
                 if all(a+1+b > s for a,b,s in zip(p,q,S))) for p in P)

@lru_cache(None)
def image(mask, rel):
    result = 0
    while mask:
        bit = mask & -mask
        result |= rel[bit.bit_length()-1]
        mask ^= bit
    return result

def compose(left, right):
    return tuple(image(row,right) for row in left)

def ndiag(r):
    return sum((row>>i)&1 for i,row in enumerate(r))

identity = tuple(1<<i for i in range(n))
gens, names, multiplicity = [], [], Counter()
for name, m, raw in records:
    t = compose(tuple(raw), seam)
    if t not in gens:
        gens.append(t)
        names.append(tuple(name))
    multiplicity[gens.index(t)] += m
print("distinct transfers and labelled multiplicities:", len(gens), sorted(multiplicity.items()))

def closure(alphabet):
    start = (0, identity)
    words = {start: ()}
    pending = deque([start])
    while pending:
        stage, value = key = pending.popleft()
        for i in alphabet:
            child = min(2,stage+1), compose(value,gens[i])
            if child not in words:
                words[child] = words[key]+(i,)
                pending.append(child)
    return words

words = closure(range(len(gens)))
print("states by length class:", sorted(Counter(stage for stage,r in words).items()))
for stage in (1,2):
    entries = [(r,w) for (k,r),w in words.items() if k == stage]
    print("class",stage,"diagonal-size histogram",sorted(Counter(ndiag(r) for r,w in entries).items()),
          "shortest-representative-length histogram",sorted(Counter(len(w) for r,w in entries).items()))
bad = sorted((w for (k,r),w in words.items() if k == 2 and not ndiag(r)), key=lambda w:(len(w),w))
if bad:
    print("shortest obstruction, lobes (base,left,right):",[names[i] for i in bad[0]])
else:
    def subset(r,t):
        return all(not (x & ~y) for x,y in zip(r,t))
    minimal = [i for i,r in enumerate(gens) if not any(j!=i and subset(t,r) for j,t in enumerate(gens))]
    print("inclusion-minimal transfers:",[(i,names[i]) for i in minimal])
    small = closure(minimal)
    print("minimal alphabet closure at length >=2, diagonal-size histogram:",
          sorted(Counter(ndiag(r) for k,r in small if k==2).items()))
    for i in minimal:
        print("minimal generator",i,"row masks:",gens[i])
    r,w = min(((r,w) for (k,r),w in words.items() if k==2),
              key=lambda rw:(ndiag(rw[0]),-len(rw[1]),rw[1]))
    print("tight representative:",[names[i] for i in w],"diagonal profiles:",
          [P[j] for j in range(n) if (r[j]>>j)&1])
print("edge-deleted Petersen exact profile pairs:",
      [(P[i],P[j]) for i,mask in enumerate(records[0][2]) for j in range(n) if mask>>j&1])
```
