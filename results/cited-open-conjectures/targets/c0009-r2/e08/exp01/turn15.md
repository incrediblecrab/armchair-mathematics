```python
import gzip, hashlib, shutil, subprocess, sys, tempfile, time
from functools import lru_cache
from itertools import combinations, pairwise
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# A single certificate bundle for all eight first-blue-edge branches.
# The same checked refutation can serve several branches: adding branch
# clauses preserves every RUP step. Save an explicit CNF generator for
# the branch clauses, including when the natural vertex order is a merge.
W = Path(tempfile.mkdtemp(prefix="p9c4-joint-", dir=".")).resolve()
if "__file__" in globals() and Path(__file__).is_file():
    shutil.copyfile(__file__, W/"regenerate.py")
start = time.monotonic()
sha = lambda b: hashlib.sha256(b).hexdigest()
print("Joint certificate directory:", W, flush=True)

rows = [int(x,16) for x in """550007e 27fc 5500078 27f0 27e0 5500040 5500000
ef00 ee00 fc00 3e800 ff000 2afe000 2c000 20f8000 f0000 2ae0000 2ac0000
2a80000 2a00000 7e00000 7c00000 7800000 7000000 6000000 4000000 0""".split()]
def direct(n, red):
    r = [[False]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        r[i][j] = r[j][i] = bool(red(i,j))
    left = right = nine = four = cycles = 0
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        nine += 1
        if r[a][i]:
            left += (r[i][b] and r[b][h] and r[h][c] and r[c][g]
                     and r[g][d] and r[d][f] and r[f][e])
            right += (r[a][h] and r[h][b] and r[b][g] and r[g][c]
                      and r[c][f] and r[f][d] and r[d][e])
    for a,b,c,d in combinations(range(n),4):
        four += 1
        cycles += not (r[a][b] or r[b][c] or r[c][d] or r[a][d])
    return nine,left,right,four,cycles
assert direct(27,lambda i,j:rows[i]>>j&1)==(4686825,0,0,17550,0)
(W/"K27-red-rows.txt").write_text(" ".join(f"{r:x}" for r in rows)+"\n")

# Independent local projector: test each possible new red edge with
# ONLY the suffix rank recurrence, and scan the quadruples literally.
# No prefix-rank propagation code from the earlier projector is used.
src = W/"project.cpp"
src.write_text(r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
U bit(int i){return U(1)<<i;}
struct Graph{
    int n=0; U r[20]{},b[20]{};
    void set(int i,int j,int blue){
        U *p=blue?b:r;p[i]|=bit(j);p[j]|=bit(i);
    }
};
bool path(const Graph &g,int x=-1,int y=-1){
    int L[20],R[20];
    fill(L,L+g.n,1);fill(R,R+g.n,1);
    for(int h=1;h<g.n;h++)for(int i=0,j=h;j<g.n;i++,j++){
        int a=L[i+1],b=R[i];
        if((g.r[i]&bit(j))||(i==x&&j==y)){
            if(a>=8||b>=8)return true;
            L[i]=max(a,b+1);R[i]=max(b,a+1);
        }else{L[i]=a;R[i]=b;}
    }
    return false;
}
bool close(Graph &g){
    for(;;){
        if(path(g))return false;
        for(int i=0;i<g.n;i++)for(int j=i+1;j<g.n;j++)
            if(!((g.r[i]|g.b[i])&bit(j))&&path(g,i,j))g.set(i,j,1);
        U old[20];copy(g.r,g.r+g.n,old);
        for(int i=0;i<g.n;i++){
            int d=__builtin_popcount(g.b[i]);
            if(d>16)return false;
            if(d==16)for(int j=0;j<g.n;j++)
                if(i!=j&&!(g.b[i]&bit(j)))g.set(i,j,0);
        }
        for(int a=0;a<g.n;a++)for(int b=a+1;b<g.n;b++)
        for(int c=b+1;c<g.n;c++)for(int d=c+1;d<g.n;d++){
            int v[]={a,b,c,d,a},miss=-1,count=0;
            for(int k=0;k<4;k++)if(!(g.b[v[k]]&bit(v[k+1]))){miss=k;count++;}
            if(!count)return false;
            if(count==1)g.set(v[miss],v[miss+1],0);
        }
        for(int i=0;i<g.n;i++)if(g.r[i]&g.b[i])return false;
        if(equal(old,old+g.n,g.r))return true;
    }
}
Graph probe(const Graph&g,int hub,vector<int> gaps,vector<int> sides,vector<int>&idx){
    Graph t;t.n=17+gaps.size();idx.assign(t.n,0);int p=0;
    for(int j=0;j<=17;j++){
        for(int k=0;k<(int)gaps.size();k++)if(gaps[k]==j)idx[17+k]=p++;
        if(j<17)idx[j]=p++;
    }
    for(int i=0;i<17;i++)for(int j=i+1;j<17;j++){
        if(g.r[i]&bit(j))t.set(idx[i],idx[j],0);
        if(g.b[i]&bit(j))t.set(idx[i],idx[j],1);
    }
    for(int k=0;k<(int)gaps.size();k++){
        int x=idx[17+k],h=idx[hub];t.set(x,h,0);
        for(int j=0;j<17;j++)if(j!=hub){
            bool in=min(x,h)<idx[j]&&idx[j]<max(x,h);
            if(in!=bool(sides[k]))t.set(x,idx[j],0);
        }
    }
    return t;
}
int main(){
    for(U w=0;w<65536;w++){
        if(__builtin_popcount(w)!=8)continue;
        int b=0;bool dyck=true;
        for(int k=0;k<16;k++){b+=w&bit(k)?1:-1;if(b<0)dyck=false;}
        if(!dyck)continue;
        for(int u=0;u<=8;u++){
            Graph g;g.n=17;
            for(int i=0;i<16;i++){
                int a=(u+1+i)%17;g.set(u,a,1);
                for(int j=i+1;j<16;j++)if(!(w&bit(i))||(w&bit(j)))
                    g.set(a,(u+1+j)%17,0);
            }
            if(!close(g))continue;
            printf("H %u %d\n",w,u);
            for(int i=0;i<17;i++)printf("C %d %u %u\n",i,g.r[i],g.b[i]);
            vector<int> G,S,idx;
            for(int gap=0;gap<=17;gap++)for(int s=0;s<2;s++){
                Graph t=probe(g,u,{gap},{s},idx);
                if(!close(t))continue;
                printf("S %d %d",gap,s);
                for(int i=0;i<18;i++)for(int j=i+1;j<18;j++){
                    if(j<17&&((g.r[i]|g.b[i])&bit(j)))continue;
                    if(t.r[idx[i]]&bit(idx[j]))printf(" %d",-(1+i*20+j));
                    if(t.b[idx[i]]&bit(idx[j]))printf(" %d",1+i*20+j);
                }
                puts("");G.push_back(gap);S.push_back(s);
            }
            for(int a=0;a<(int)G.size();a++)for(int b=0;b<(int)G.size();b++){
                if(G[a]>G[b])continue;
                Graph t=probe(g,u,{G[a],G[b]},{S[a],S[b]},idx);
                if(!close(t)){printf("P %d %d 2\n",a,b);continue;}
                int i=idx[17],j=idx[18],c=t.b[i]&bit(j)?1:t.r[i]&bit(j)?-1:0;
                if(c)printf("P %d %d %d\n",a,b,c);
            }
        }
    }
}
''')
exe = W/"project"
subprocess.run(["c++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True,timeout=20)
table = subprocess.check_output([str(exe)],timeout=48)
(W/"templates.txt").write_bytes(table)
assert sha(table)=="482016ea7dbf69b41af9206d0e4dfbc0e8435d7af700bc887468285ee826d5d9",sha(table)
print("Independent projector reproduced the complete table byte for byte.",flush=True)
T={}
for line in table.decode().splitlines():
    tag,*z=line.split(); z=list(map(int,z))
    if tag=="H":
        core,slots,pairs=[],[],[]
        T[tuple(z)]=(core,slots,pairs)
    elif tag=="C": core.append(z)
    elif tag=="S": slots.append(z)
    else: pairs.append(z)
assert len(T)==107
E={ij:i for i,ij in enumerate(combinations(range(28),2),1)}
def edge(i,j):return E[min(i,j),max(i,j)]
def neg(x):return not x if type(x) is bool else -x
def emit(F,*xs):
    if not any(x is True for x in xs):F.append([x for x in xs if x is not False])
def savecnf(name,F):
    with gzip.open(W/(name+".cnfpart.gz"),"wb",compresslevel=1) as f:
        for cl in F:f.write((" ".join(map(str,cl))+" 0\n").encode())

manifest={}
def prove(name,H,F,decode):
    with Glucose4(bootstrap_with=H,with_proof=True) as s:
        s.append_formula(F)
        if s.solve():
            blue=decode({x for x in s.get_model() if x>0})
            mask=sum(1<<(e-1) for ij,e in E.items() if ij in blue)
            counts=direct(28,lambda i,j:(i,j) not in blue)
            print("SAT",name,"lexicographic blue mask",hex(mask),"counts",counts,flush=True)
            assert counts==(6906900,0,0,20475,0)
            (W/"K28.witness").write_text(hex(mask)+"\n")
            raise SystemExit
        s.prfile.seek(0)
        h=hashlib.sha256(); ct=0; done=root=False
        with Minisat22(bootstrap_with=H) as v,gzip.open(W/(name+".rup.gz"),"wb",compresslevel=1) as out:
            v.append_formula(F)
            for ln in s.prfile:
                if ln.startswith(b"d "):continue
                ls=list(map(int,ln.split()));assert ls and ls.pop()==0
                if not root:
                    ok,_=v.propagate(assumptions=[-x for x in ls])
                    assert not ok or v.get_status() is False,(name,ct,ls)
                h.update(ln);out.write(ln);ct+=1
                if not ls:done=True;break
                if not root:root=not v.add_clause(ls,no_return=False)
            if not done:
                ok,_=v.propagate()
                assert root or not ok or v.get_status() is False
                h.update(b"0\n");out.write(b"0\n");ct+=1
    manifest[name]=(ct,h.hexdigest())

# The low-degree stratum: |blue|>=210 and maximum degree <=15
# force 15-regularity and equality in every rank increment bound.
F=[]; D={}; top=len(E)
for h in range(1,28):
    for i in range(28-h):
        for s in (0,1):
            for k in range(2,min(8,h+1)+1):
                top+=1;D[s,i,i+h,k]=top
def ge(s,i,j,k):
    return True if k<=1 else D.get((s,i,j,k),False)
for (i,j),e in E.items():
    for s in (0,1):
        a,b=(i+1,j) if s==0 else (i,j-1)
        c,d=(i,j-1) if s==0 else (i+1,j)
        for k in range(2,10):
            q,skip,take=ge(s,i,j,k),ge(s,a,b,k),ge(1-s,c,d,k-1)
            for cl in ((neg(skip),q),(e,neg(take),q),(-e,neg(q),skip),
                       (e,neg(q),take),(neg(q),ge(s,i,j,k-1))):
                emit(F,*cl)
for u in range(28):
    emit(F,ge(0,0,u,min(8,u+1)));emit(F,ge(1,u,27,min(8,28-u)))
    c=CardEnc.equals([edge(u,v) for v in range(28) if v!=u],15,top_id=top,encoding=EncType.seqcounter)
    top=c.nv;F.extend(c.clauses)
for a,b,c,d in combinations(range(28),4):emit(F,-E[a,b],-E[b,c],-E[c,d],-E[a,d])
for (i,j),e in E.items():
    for arc in (range(i+1,j),list(range(j+1,28))+list(range(i))):
        if len(arc)<4:
            for k in arc:
                if len(arc)<2:emit(F,-edge(i,k),-edge(j,k))
                else:emit(F,e,-edge(i,k),-edge(j,k))
savecnf("regular",F)
prove("regular",F,[],lambda pos:{ij for ij,e in E.items() if e in pos})
print("15-regular stratum:",manifest["regular"],flush=True)

# Universal freely merged two-chain encoding.
F=[];top=len(E)
def var():
    global top
    top+=1
    return top
def add(*xs):emit(F,*xs)
G={(x,j):var() for x in range(17,28) for j in range(17)}
for (x,j),q in G.items():
    if j:add(-G[x,j-1],q)
    if x>17:add(-q,G[x-1,j])
def before(i,j):
    if i<17<=j:return -G[j,i]
    if j<17<=i:return G[i,j]
    return i<j
@lru_cache(None)
def between(i,k,j):
    x,y=before(i,k),before(k,j)
    if type(x) is bool:return y if x else neg(y)
    if type(y) is bool:return x if y else neg(x)
    q=var()
    add(-q,-x,y);add(-q,x,-y);add(q,x,y);add(q,-x,-y)
    return q
R={(a,b,k):var() for a in range(28) for b in range(28) if a!=b for k in range(2,8)}
def rank(a,b,k):
    if k==1:return -edge(a,b)
    if k==8:return False
    return R[a,b,k]
for (a,b,k),q in R.items():add(-q,rank(a,b,k-1))
for i in range(28):
    for j in range(28):
        if i==j:continue
        for k in range(28):
            if k in (i,j):continue
            mid=between(min(i,j),k,max(i,j))
            if mid is False:continue
            for t in range(2,9):
                add(neg(mid),edge(i,j),neg(rank(j,k,t-1)),rank(i,j,t))
def orient(i,j,k):
    a,b,c=sorted((i,j,k))
    z=True if c<17 or a>=17 else neg(between(a,c,b) if b<17 else between(b,a,c))
    return neg(z) if ((i>j)+(i>k)+(j>k))%2 else z
for a,b,c,d in combinations(range(28),4):
    for i,j,k in ((b,c,d),(b,d,c),(c,b,d)):
        per=(-edge(a,i),-edge(i,j),-edge(j,k),-edge(k,a))
        v,z=orient(a,i,j),orient(a,j,k)
        add(*per,neg(v),neg(z));add(*per,v,z)
for i in range(28):
    c=CardEnc.atmost([edge(i,j) for j in range(28) if j!=i],16,top_id=top,encoding=EncType.seqcounter)
    top=c.nv;F.extend(c.clauses)
assert len(F)==232594
savecnf("merge",F)
def decode(pos):
    order=sorted(range(28),key=lambda i:(i,1,0) if i<17 else
                 (sum(G[i,j] not in pos for j in range(17)),0,i))
    return {(i,j) for i,j in E if edge(order[i],order[j]) in pos}

# Explicit branch CNF parts. For a reflected template both the forward
# branch and its reflection are included as ALTERNATIVE instances, never
# as simultaneous restrictions. Either may use the unrestricted proof.
def at(i,p):
    if i<17:
        t=p-i
        if not 0<=t<=11:return None
        return ([G[16+t,i]] if t else [])+([-G[17+t,i]] if t<11 else [])
    t=p-(i-17)
    if not 0<=t<=17:return None
    return ([-G[i,t-1]] if t else [])+([G[i,t]] if t<17 else [])
path=(0,27,1,26,2,25,3,24,4)
for b in range(1,9):
    prefix=list(pairwise(path))[:b]
    savecnf(f"b{b}-regular",[[edge(i,j)*(1 if k==b-1 else -1)] for k,(i,j) in enumerate(prefix)])
    for rev in (0,1):
        C=[]
        for k,(p,q) in enumerate(prefix):
            if rev:p,q=27-p,27-q
            for i in range(28):
                a=at(i,p)
                if a is None:continue
                for j in range(28):
                    if i==j:continue
                    z=at(j,q)
                    if z is not None:
                        C.append([-v for v in a+z]+[edge(i,j)*(1 if k==b-1 else -1)])
        savecnf(f"b{b}-merge-r{rev}",C)

for idx,(key,(core,slots,pairs)) in enumerate(sorted(T.items()),1):
    H=[]; V=top; S={}; u=key[1]
    for i,r,b in core:
        for j in range(i+1,17):
            if (r|b)>>j&1:H.append([edge(i,j) if b>>j&1 else -edge(i,j)])
    for x in range(17,28):
        H.append([-edge(x,u)])
        row=[]
        for a,(gap,side,*units) in enumerate(slots):
            V+=1;q=V;row.append(q);S[x,a]=q
            if gap:H.append([-q,-G[x,gap-1]])
            if gap<17:H.append([-q,G[x,gap]])
            for lit in units:
                i,j=divmod(abs(lit)-1,20)
                e=edge(i,x if j==17 else j)
                H.append([-q,e if lit>0 else -e])
        H.append(row)
    for x,y in combinations(range(17,28),2):
        for a,b,c in pairs:
            cl=[-S[x,a],-S[y,b]]
            if c!=2:cl.append(edge(x,y) if c==1 else -edge(x,y))
            H.append(cl)
    name="%04x-%d"%key
    savecnf(name,H)
    prove(name,H,F,decode)
    if idx%10==0 or idx==107:
        print("Checked hub refutations",idx,"of 107; elapsed",round(time.monotonic()-start,1),flush=True)

# A replay index names clause parts followed by their RUP proof. Prefix
# formulas may be appended after unrestricted checking, by RUP monotonicity.
assert len(manifest)==108
for b in range(1,9):
    lines=[f"regular b{b}-regular : regular"]
    for key in sorted(T):
        name="%04x-%d"%key
        for rev in (0,1):
            lines.append(f"{name} merge b{b}-merge-r{rev} : {name}")
    (W/f"branch{b}.index").write_text("\n".join(lines)+"\n")
    print("first-blue branch",b,"coverage entries",len(lines),
          "index SHA256",sha((W/f"branch{b}.index").read_bytes()),flush=True)
(W/"proofs.manifest").write_text("".join(f"{k} {c} {d}\n" for k,(c,d) in manifest.items()))
print("ALL EIGHT COVERED; distinct checked refutations",len(manifest),
      "RUP additions",sum(x[0] for x in manifest.values()),
      "manifest SHA256",sha((W/"proofs.manifest").read_bytes()),flush=True)
```
