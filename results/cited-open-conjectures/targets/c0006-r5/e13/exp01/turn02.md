```python
from itertools import combinations
from math import comb
from pathlib import Path
import tempfile, shutil, subprocess, time
import numpy as np

work = Path(tempfile.mkdtemp(prefix="mc7_four_", dir=".")).resolve()
print("work:", work, flush=True)
n = 39
red = np.fromfunction(lambda i,j: abs(i-j) >= 6, (n,n), dtype=int)
tog = {1:[11,35,37,39],2:[8,9,10],3:[9,10],4:[7,8,9,35,37,39],
       5:[7,8,9,10,35,37,39],6:[8,9,10,11,35,37,39],8:[14],9:[14],
       30:[35,36],31:[35,38],32:[35,37,38],33:[35,37],34:[35,37,39]}
for i,js in tog.items():
    for j in js:
        red[i-1,j-1] ^= True
        red[j-1,i-1] ^= True

def blue_masks(mat):
    B = [sum(1<<int(j) for j in np.flatnonzero(~row) if j!=i) for i,row in enumerate(mat)]
    def walk(v,lo,hi,right,need,mask):
        if not need:
            yield mask
            return
        a,b = (lo+need-1,hi) if right else (lo,hi-need+1)
        if a>b:
            return
        cand = B[v] & ((1<<(b+1))-(1<<a))
        while cand:
            bit = cand & -cand
            cand -= bit
            w = bit.bit_length()-1
            yield from walk(w,lo if right else w+1,w-1 if right else hi,
                            not right,need-1,mask|bit)
    for i in range(33):
        yield from walk(i,i+1,38,True,6,1<<i)

ab = np.triu_indices(35,1)
D = np.fromiter((sum(1<<i for i in c) for c in combinations(range(n),4)),
                dtype=np.uint64,count=comb(n,4))
groups = []
for step in (1,-1):
    for start in range(n):
        order = (start+step*np.arange(n))%n
        mat = red[np.ix_(order,order)]
        paths = list(blue_masks(mat))
        live = D
        for p in paths:
            live = live[(live & np.uint64(p)) != 0]
            if not len(live):
                break
        if len(live):
            groups.append((len(paths),start+1,step,mat,live))
assert len(groups)==23 and sum(len(g[-1]) for g in groups)==75596
seen = set()
keys = []
for count,start,step,mat,live in sorted(groups,key=lambda g:g[:3]):
    reps = []
    for d in map(int,live):
        ix = np.array([i for i in range(n) if not d>>i&1])
        key = np.packbits(mat[ix[ab[0]],ix[ab[1]]]).tobytes()
        if key not in seen:
            seen.add(key)
            reps.append(d)
    if reps:
        stem = f"o{start}_{step}"
        keys.append(stem)
        with (work/(stem+".in")).open("w") as f:
            for row in mat:
                print("".join(map(str,row.astype(int))),file=f)
            print(len(reps),file=f)
            print(*reps,sep="\n",file=f)
    print("order",start,step,"AP",count,"cores",len(live),"previously unseen",len(reps))
(work/"keys").write_text("\n".join(keys)+"\n")
print("distinct ordered cores:",len(seen),flush=True)

# For each of the 14 (pattern, new-vertex rank) pairs enumerate precisely
# the six-tuples whose already-coloured edges match. Index their supports
# by original gap, forbidden colour, and the one or two old neighbours.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
int pop(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
int mat[39][39], t[6], prevs[6][3], npv[6], nb[2], nn, role, col;
struct Group {int c,a,b;vector<U> supports;};
vector<U> tab[40][2][39][39];
vector<Group> groups[40];
void gen(int h,int lo,U s){
    if(h==6){
        int a=t[nb[0]],b=t[nb[nn-1]];
        if(a>b)swap(a,b);
        int g0=role?t[role-1]+1:0,g1=role<6?t[role]:39;
        for(int g=g0;g<=g1;g++)tab[g][col][a][b].push_back(s);
        return;
    }
    for(int v=lo;v<=39-(6-h);v++){
        bool ok=true;
        for(int k=0;k<npv[h];k++)if(mat[t[prevs[h][k]]][v]!=col){ok=false;break;}
        if(ok){t[h]=v;gen(h+1,v+1,s|bit(v));}
    }
}
void prepare(){
    const int seq[2][8]={{0,6,1,5,2,4,3,-1},{0,1,2,3,4,5,6,0}};
    for(col=0;col<2;col++)for(role=0;role<7;role++){
        fill(npv,npv+6,0); nn=0;
        for(int e=0;e<6+col;e++){
            int u=seq[col][e],v=seq[col][e+1];
            if(u>v)swap(u,v);
            if(u==role)nb[nn++]=v-1;
            else if(v==role)nb[nn++]=u;
            else {u-=u>role;v-=v>role;prevs[v][npv[v]++]=u;}
        }
        gen(0,0,0);
    }
    for(int g=0;g<=39;g++)for(int c=0;c<2;c++)for(int a=0;a<39;a++)for(int b=a;b<39;b++){
        auto &v=tab[g][c][a][b];
        if(!v.empty())groups[g].push_back({c,a,b,move(v)});
    }
}
struct Sat {
    U imp[2][39]{},unit[2]{};
    bool prop(U &B,U &R,U b,U r)const{
        while(b|r){
            B|=b;R|=r;
            if(B&R)return false;
            U x=0,y=0;
            while(b){y|=imp[0][idx(b)];b&=b-1;}
            while(r){x|=imp[1][idx(r)];r&=r-1;}
            b=x&~B;r=y&~R;
        }
        return true;
    }
    bool solve(U alive)const{
        U b=0,r=0;
        if(!prop(b,r,unit[0],unit[1]))return false;
        while(U left=alive&~(b|r)){
            U v=left&-left,B=b,R=r;
            if(prop(B,R,0,v)){b=B;r=R;}
            else if(!prop(b,r,v,0))return false;
        }
        return true;
    }
};
bool screen(int g,U d){
    Sat s;
    for(auto &q:groups[g]){
        if(d&(bit(q.a)|bit(q.b)))continue;
        for(U support:q.supports)if(!(support&d)){
            s.imp[q.c][q.a]|=bit(q.b);s.imp[q.c][q.b]|=bit(q.a);
            if(q.a==q.b)s.unit[1-q.c]|=bit(q.a);
            break;
        }
    }
    return s.solve((bit(39)-1)^d);
}
int main(int argc,char**argv){
    ifstream in(argv[1]);ofstream out(argv[2]);
    for(int i=0;i<39;i++){string s;in>>s;for(int j=0;j<39;j++)mat[i][j]=s[j]-'0';}
    int n;in>>n;prepare();
    long long hist[37]{}, profiles=0;
    for(int i=0;i<n;i++){
        U d,F=0;in>>d;
        for(int g=0;g<=39;g++)if((!g||!(d&bit(g-1)))&&screen(g,d))F|=bit(g);
        out<<d<<" "<<F<<"\n";
        int h=pop(F);hist[h]++;profiles+=(long long)h*(h+1)*(h+2)*(h+3)/24;
    }
    cout<<argv[1]<<" feasible-gap histogram";
    for(int i=0;i<=36;i++)if(hist[i])cout<<" "<<i<<":"<<hist[i];
    cout<<" four-gap multisets "<<profiles<<endl;
}
'''
(work/"screen.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc:
    subprocess.run([cc,"-std=c++17","-O3","screen.cpp","-o","screen"],cwd=work,check=True)
    t0 = time.monotonic()
    for stem in keys:
        left = 205-(time.monotonic()-t0)
        if left<=0:
            break
        try:
            p = subprocess.run(["./screen",stem+".in",stem+".tmp"],cwd=work,
                               timeout=left,check=True,capture_output=True,text=True)
        except subprocess.TimeoutExpired:
            print("time slice ended at",stem,flush=True)
            break
        (work/(stem+".tmp")).replace(work/(stem+".gaps"))
        print(p.stdout.strip(),flush=True)
else:
    print("No native compiler; exact core representatives saved for the Python solver.")
```
