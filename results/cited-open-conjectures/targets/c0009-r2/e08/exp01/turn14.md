```python
import gzip, hashlib, subprocess, sys, tempfile, time
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

W = Path(tempfile.mkdtemp(prefix="p9c4-allhubs-", dir=".")).resolve()
start = time.monotonic()
src = W/"templates.cpp"
src.write_text(r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
U bit(int x){return 1u<<x;}
struct G{
    int n=0;
    U r[20]{},b[20]{};
    void set(int i,int j,bool blue){U *v=blue?b:r;v[i]|=bit(j);v[j]|=bit(i);}
};
bool close(G &g){
    int n=g.n,L[20][20],R[20][20],P[20][20],Q[20][20];
    for(;;){
        for(int i=0;i<n;++i){
            if(g.r[i]&g.b[i])return false;
            L[i][i]=R[i][i]=1;
        }
        for(int h=1;h<n;++h)for(int i=0,j=h;j<n;++i,++j){
            int x=L[i+1][j],y=R[i][j-1];
            if(g.r[i]&bit(j)){
                L[i][j]=max(x,1+y);R[i][j]=max(y,1+x);
                if(max(L[i][j],R[i][j])>8)return false;
            }else{L[i][j]=x;R[i][j]=y;}
        }
        for(int h=n-1;h>=0;--h)for(int i=0,j=h;j<n;++i,++j){
            P[i][j]=i?max(P[i-1][j],(g.r[i-1]&bit(j))?1+Q[i-1][j]:0):0;
            Q[i][j]=j+1<n?max(Q[i][j+1],(g.r[i]&bit(j+1))?1+P[i][j+1]:0):0;
            if(h && max(P[i][j]+R[i][j-1],Q[i][j]+L[i+1][j])>=8)g.set(i,j,true);
        }
        U more[20]{};
        for(int i=0;i<n;i++){
            int d=__builtin_popcount(g.b[i]);
            if(d>16)return false;
            if(d==16)more[i]=(bit(n)-1)&~(bit(i)|g.b[i]);
            for(int j=i+1;j<n;j++){
                U c=g.b[i]&g.b[j],in=bit(j)-bit(i+1);
                if(!c)continue;
                if((c&in)&&(c&~in))return false;
                U opp=(c&in)?~in:in;
                more[i]|=g.b[j]&opp&~bit(i);more[j]|=g.b[i]&opp&~bit(j);
            }
        }
        bool ch=false;
        for(int i=0;i<n;i++){
            if((more[i]|g.r[i])&g.b[i])return false;
            U e=more[i]&~g.r[i];
            while(e){g.set(i,__builtin_ctz(e),false);ch=true;e&=e-1;}
        }
        if(!ch)return true;
    }
}
G probe(const G&core,int u,const vector<int>&gaps,const vector<int>&sides,vector<int>&idx){
    G t;t.n=17+gaps.size();idx.assign(t.n,0);
    int h=0;
    for(int k=0;k<=17;k++){
        for(int x=0;x<(int)gaps.size();x++)if(gaps[x]==k)idx[17+x]=h++;
        if(k<17)idx[k]=h++;
    }
    for(int i=0;i<17;i++)for(int j=i+1;j<17;j++){
        if(core.r[i]&bit(j))t.set(idx[i],idx[j],false);
        if(core.b[i]&bit(j))t.set(idx[i],idx[j],true);
    }
    for(int k=0;k<(int)gaps.size();k++){
        int x=idx[17+k],v=idx[u];
        t.set(x,v,false);
        for(int j=0;j<17;j++)if(j!=u){
            bool in=min(x,v)<idx[j]&&idx[j]<max(x,v);
            if(in!=bool(sides[k]))t.set(x,idx[j],false);
        }
    }
    return t;
}
int main(){
    for(U w=0;w<65536;w++){
        if(__builtin_popcount(w)!=8)continue;
        int b=0;bool dyck=true;
        for(int k=0;k<16;k++){b+=(w&bit(k))?1:-1;if(b<0)dyck=false;}
        if(!dyck)continue;
        for(int u=0;u<=8;u++){
            G g;g.n=17;
            for(int k=0;k<16;k++){
                int a=(u+1+k)%17;g.set(u,a,true);
                for(int l=k+1;l<16;l++)if(!(w&bit(k))||(w&bit(l)))g.set(a,(u+1+l)%17,false);
            }
            if(!close(g))continue;
            printf("H %u %d\n",w,u);
            for(int i=0;i<17;i++)printf("C %d %u %u\n",i,g.r[i],g.b[i]);
            vector<int> gaps,sides,idx;
            for(int gap=0;gap<=17;gap++)for(int s=0;s<2;s++){
                G t=probe(g,u,{gap},{s},idx);if(!close(t))continue;
                printf("S %d %d",gap,s);
                for(int i=0;i<18;i++)for(int j=i+1;j<18;j++){
                    if(j<17&&((g.r[i]|g.b[i])&bit(j)))continue;
                    int a=idx[i],b=idx[j];
                    if(t.r[a]&bit(b))printf(" %d",-(1+i*20+j));
                    if(t.b[a]&bit(b))printf(" %d",1+i*20+j);
                }
                puts("");gaps.push_back(gap);sides.push_back(s);
            }
            for(int a=0;a<(int)gaps.size();a++)for(int b=0;b<(int)gaps.size();b++){
                if(gaps[b]<gaps[a])continue;
                G t=probe(g,u,{gaps[a],gaps[b]},{sides[a],sides[b]},idx);
                if(!close(t)){printf("P %d %d 2\n",a,b);continue;}
                int v=idx[17],z=idx[18],c=(t.b[v]&bit(z))?1:(t.r[v]&bit(z))?-1:0;
                if(c)printf("P %d %d %d\n",a,b,c);
            }
        }
    }
}
''')
exe = W/"templates"
subprocess.run(["c++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True,timeout=20)
data = subprocess.check_output([str(exe)],timeout=30)
(W/"templates.txt").write_bytes(data)
templates = {}
for line in data.decode().splitlines():
    tag,*z = line.split()
    z = [int(x) for x in z]
    if tag=="H":
        core,slots,pairs=[],[],[]
        templates[tuple(z)]=(core,slots,pairs)
    elif tag=="C": core.append(z)
    elif tag=="S": slots.append(z)
    else: pairs.append(z)
assert len(templates)==107
print("Templates:",len(templates),"SHA256 of replayable projection table:",hashlib.sha256(data).hexdigest(),flush=True)

# The clauses for the freely merged two chains are identical across templates.
n=28
E={ij:i for i,ij in enumerate(combinations(range(n),2),1)}
def edge(a,b): return E[min(a,b),max(a,b)]
top=len(E)
def var():
    global top
    top+=1
    return top
def neg(x): return not x if type(x) is bool else -x
F=[]
def add(*xs):
    if not any(x is True for x in xs):
        F.append([x for x in xs if x is not False])
G={(x,j):var() for x in range(17,n) for j in range(17)}
for (x,j),q in G.items():
    if j: add(-G[x,j-1],q)
    if x>17: add(-q,G[x-1,j])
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
R={(a,b,k):var() for a in range(n) for b in range(n) if a!=b for k in range(2,8)}
def rank(a,b,k):
    if k==1:return -edge(a,b)
    if k==8:return False
    return R[a,b,k]
for (a,b,k),v in R.items(): add(-v,rank(a,b,k-1))
for i in range(n):
    for j in range(n):
        if i==j: continue
        for k in range(n):
            if k in (i,j):continue
            mid=between(min(i,j),k,max(i,j))
            if mid is False:continue
            for t in range(2,9):
                add(neg(mid),edge(i,j),neg(rank(j,k,t-1)),rank(i,j,t))
def orient(i,j,k):
    a,b,c=sorted((i,j,k))
    z=True if c<17 or a>=17 else neg(between(a,c,b) if b<17 else between(b,a,c))
    return neg(z) if ((i>j)+(i>k)+(j>k))%2 else z
for a,b,c,d in combinations(range(n),4):
    for i,j,k in ((b,c,d),(b,d,c),(c,b,d)):
        per=(-edge(a,i),-edge(i,j),-edge(j,k),-edge(k,a))
        v,z=orient(a,i,j),orient(a,j,k)
        add(*per,neg(v),neg(z));add(*per,v,z)
for i in range(n):
    c=CardEnc.atmost([edge(i,j) for j in range(n) if j!=i],16,top_id=top,encoding=EncType.seqcounter)
    top=c.nv;F.extend(c.clauses)
base_top=top
def instance(key):
    core,slots,pairs=templates[key]
    H=[]; V=base_top
    u=key[1]
    for i,r,b in core:
        for j in range(i+1,17):
            if (r|b)>>j&1:H.append([edge(i,j) if b>>j&1 else -edge(i,j)])
    S={}
    for x in range(17,n):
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
    for x,y in combinations(range(17,n),2):
        for a,b,c in pairs:
            cl=[-S[x,a],-S[y,b]]
            if c!=2:cl.append(edge(x,y) if c==1 else -edge(x,y))
            H.append(cl)
    return H

def direct(model):
    pos={x for x in model if x>0}
    order=sorted(range(n),key=lambda i:(i,1,0) if i<17 else
                 (sum(G[i,j] not in pos for j in range(17)),0,i))
    mask=sum(1<<k for k,(i,j) in enumerate(combinations(range(n),2)) if edge(order[i],order[j]) in pos)
    r=[[False]*n for _ in range(n)]
    for (i,j),e in E.items():r[i][j]=r[j][i]=not(mask>>(e-1)&1)
    lo=hi=cyc=nine=four=0
    for a,b,c,d,e,f,g,h,i in combinations(range(n),9):
        nine+=1
        if r[a][i]:
            lo+=r[i][b] and r[b][h] and r[h][c] and r[c][g] and r[g][d] and r[d][f] and r[f][e]
            hi+=r[a][h] and r[h][b] and r[b][g] and r[g][c] and r[c][f] and r[f][d] and r[d][e]
    for a,b,c,d in combinations(range(n),4):
        four+=1;cyc+=not(r[a][b] or r[b][c] or r[c][d] or r[a][d])
    print("Lexicographic blue mask:",hex(mask),"counts:",nine,lo,hi,four,cyc,flush=True)
    assert (nine,lo,hi,four,cyc)==(6906900,0,0,20475,0)
    (W/"witness").write_text(hex(mask)+"\n")

def attempt(key,budget):
    name="%04x-%d"%key
    H=instance(key)
    with Glucose4(bootstrap_with=H,with_proof=True) as s:
        s.append_formula(F)
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans is None:return "unknown",0
        if ans:
            direct(s.get_model())
            return "sat",0
        s.prfile.seek(0)
        # Keep the original file order, with deletions ignored on replay.
        ct=0; root=False; done=False; h=hashlib.sha256()
        with Minisat22(bootstrap_with=H) as v,gzip.open(W/(name+".rup.gz"),"wb",compresslevel=1) as out:
            v.append_formula(F)
            for ln in s.prfile:
                if ln.startswith(b"d "):continue
                ls=list(map(int,ln.split()))
                assert ls and ls.pop()==0
                if not root:
                    ok,_=v.propagate(assumptions=[-x for x in ls])
                    assert not ok or v.get_status() is False,(name,ct,ls)
                h.update(ln);out.write(ln);ct+=1
                if not ls:done=True;break
                if not root:root=not v.add_clause(ls,no_return=False)
            if not done:
                ok,_=v.propagate()
                assert root or not ok or v.get_status() is False
                out.write(b"0\n");h.update(b"0\n");ct+=1
    with (W/"manifest").open("a") as f:f.write(f"{name} {ct} {h.hexdigest()}\n")
    return "checked",ct

keys=sorted(templates)
checked={}; unresolved=set(keys)
print("Universal clauses",len(F),"projection slots",sum(len(c[1]) for c in templates.values()),flush=True)
for budget in (30000,140000,500000):
    for key in keys:
        if key not in unresolved:continue
        if time.monotonic()-start>272 or (W/"witness").exists():break
        kind,k=attempt(key,budget)
        if kind=="checked":
            checked[key]=k;unresolved.remove(key)
        print("%04x-%d"%key,kind,k,"elapsed",round(time.monotonic()-start,1),flush=True)
    if not unresolved or (W/"witness").exists() or time.monotonic()-start>272:break
print("Checked",len(checked),"additions",sum(checked.values()),"remaining",len(unresolved),
      ["%04x-%d"%k for k in sorted(unresolved)],flush=True)
if (W/"manifest").exists():
    print("Retained certificate directory",W,"manifest SHA256",hashlib.sha256((W/"manifest").read_bytes()).hexdigest(),flush=True)
```
