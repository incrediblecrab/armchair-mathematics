```python
import itertools as it
import math
import os
import shutil
import subprocess
import tempfile
import numpy as np

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def automaton(s,k):
    n = 13+k
    def masks(n,k):
        return np.array([sum(1<<p for p in t) for t in it.combinations(range(n),k)],np.int32)
    old,new = masks(13,s),masks(n,k)
    ins = ((new[:,None]>>np.arange(n))&1).astype(bool)
    idx = np.maximum(0,(~ins).cumsum(axis=1)-1)
    shape = len(old),len(new)
    m = math.prod(shape)
    full = (1<<m)-1
    X = [pack(np.broadcast_to(ins[:,p],shape)) for p in range(n)]
    D = [pack((((old[:,None]>>idx[None,:,p])&1)!=0)&~ins[None,:,p]) for p in range(n)]
    red = [[0]*n for _ in range(n)]
    for i,j in it.combinations(range(n),2):
        red[i][j] = full ^ ((X[i]&D[j])|(X[j]&D[i]))
    L = R = red
    for z in range(3,15):
        U,V = [[0]*n for _ in range(n)],[[0]*n for _ in range(n)]
        for j in range(z-1,n):
            a = 0
            for i in range(j-z+1,-1,-1):
                a |= R[i+1][j]
                U[i][j] = a&red[i][j]
        for i in range(n-z+1):
            a = 0
            for j in range(i+z-1,n):
                a |= L[i][j-1]
                V[i][j] = a&red[i][j]
        L,R = U,V
    for i,j in it.combinations(range(n),2):
        full &= ~(L[i][j]|R[i][j])
    hit = np.unpackbits(np.frombuffer(full.to_bytes((m+7)//8,"little"),np.uint8),
                        bitorder="little",count=m).reshape(shape)
    oi,ni = hit.nonzero()
    code = np.zeros(len(oi),np.int64)
    for p in range(n):
        dig = np.where(ins[ni,p],2,(old[oi]>>idx[ni,p])&1)
        code = 3*code+dig
    code.sort()
    # Minimize the trie bottom-up. State 0 is failure; 1 accepts a complete word.
    states = np.ones(len(code),np.int32)
    rows = [np.zeros((2,3),np.int32)]
    offset = 2
    for _ in range(n):
        parents,inv = np.unique(code//3,return_inverse=True)
        a = np.zeros((len(parents),3),np.int32)
        a[inv,code%3] = states
        distinct,which = np.unique(a,axis=0,return_inverse=True)
        rows.append(distinct)
        states = (which+offset).astype(np.int32)
        offset += len(distinct)
        code = parents
    return np.vstack(rows),int(states[0])

source = r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cstring>
#include <chrono>
using namespace std;
using u8=unsigned char;
using ull=unsigned long long;
const int M[8]={3,5,4,4,4,4,4,4};
struct Node {int next[3];};
struct DFA {int d[8],start;vector<Node> tab;};
vector<DFA> F;
bool red[8][8]; int deg[8],p[8],w[32],depthlimit;
ull nodes[33]={},calls=0,stopat;
bool done=false;
chrono::steady_clock::time_point deadline;

struct State{
    u8 a[2][32]={}; // number of inner row deletions already charged
    int f[24]={},outer[2]={},inner[2]={};
};
int rowcap(int i,int h){return min(6,(31-i+1-h)/2);}
int colcap(int j,int h){return min(6,(j+h)/2);}

void dfs(int j,const State &s){
    ++nodes[j];
    if(j==32){
        printf("FULL ");for(int i:w)printf("%d",i);puts("");done=true;return;
    }
    if(j==depthlimit)return;
    if((++calls&16383)==0 && (calls>=stopat || chrono::steady_clock::now()>deadline)){
        done=true;return;
    }
    for(int x=0;x<8 && !done;x++)if(p[x]<M[x]){
        int left=0;
        for(int y=0;y<8;y++)if(red[x][y])left+=p[y];
        int right=deg[x]-left;
        State t=s;
        t.outer[0]+=max(0,min({6,j+1,31-j})-right)+max(0,min({6,j,31-j})-left);
        t.outer[1]+=max(0,min({6,j,31-j})-right)+max(0,min({6,j,32-j})-left);
        if(t.outer[0]>1||t.outer[1]>1)continue;
        bool ok=true;
        for(int k=0;k<(int)F.size();k++){
            int d=F[k].d[x];
            if(d>=0 && !(t.f[k]=F[k].tab[t.f[k]].next[d])){ok=false;break;}
        }
        if(!ok)continue;
        // Inner peeling: nearest red edge per row, then nearest per column,
        // alternating; run both choices of starting side. All decisions in
        // this column are final, regardless of the yet unchosen suffix.
        for(int h=0;h<2 && ok;h++){
            int c=0;
            for(int i=j-1;i>=0;i--)if(red[w[i]][x]){
                int r=t.a[h][i];
                if(2*r+1+h < 2*c+2-h){
                    if(++t.a[h][i]>rowcap(i,h)){ok=false;break;}
                }else if(++c>colcap(j,h)){ok=false;break;}
            }
            if(!ok)break;
            t.inner[h]+=colcap(j,h)-c;
            if(t.inner[h]>1)ok=false;
        }
        if(!ok)continue;
        p[x]++;w[j]=x;
        int future[8]={};
        for(int y=0;y<8;y++)for(int z=0;z<8;z++)if(red[y][z])future[y]+=M[z]-p[z];
        for(int h=0;h<2 && ok;h++){
            int miss=t.inner[h];
            for(int i=0;i<=j && miss<=1;i++)
                miss+=max(0,rowcap(i,h)-t.a[h][i]-future[w[i]]);
            if(miss>1)ok=false;
        }
        if(ok)dfs(j+1,t);
        p[x]--;
    }
}
int main(int argc,char**argv){
    FILE *f=fopen(argv[1],"rb");int nf;fread(&nf,4,1,f);
    F.resize(nf);State root;
    for(int k=0;k<nf;k++){
        int n; auto &z=F[k];fread(z.d,4,8,f);fread(&n,4,1,f);fread(&z.start,4,1,f);
        z.tab.resize(n);fread(z.tab.data(),sizeof(Node),n,f);root.f[k]=z.start;
    }
    fclose(f);
    for(int x=0;x<8;x++){
        deg[x]=-1;
        for(int y=0;y<8;y++){int d=(x-y+8)%8;red[x][y]=(d!=1&&d!=4&&d!=7);if(red[x][y])deg[x]+=M[y];}
    }
    depthlimit=atoi(argv[2]);stopat=strtoull(argv[3],0,10);
    deadline=chrono::steady_clock::now()+chrono::seconds(atoi(argv[4]));
    dfs(0,root);
    printf("limit %d %s nodes by length:",depthlimit,done?"STOPPED":"EXHAUSTED");
    for(int i=0;i<=depthlimit;i++)printf(" %llu",nodes[i]);puts("");return 0;
}
'''
M = (3,5,4,4,4,4,4,4)
blue = lambda x,y: (x-y)%8 in (1,4,7)
with tempfile.TemporaryDirectory() as td:
    path = lambda x: os.path.join(td,x)
    tables,entries = {},[]
    for h in ((1,4,7),(1,4,6),(1,3,6)):
        for x in set(range(8))-set(h):
            s = sum(M[y] for y in h if blue(x,y))
            if s==13:
                continue
            key = s,M[x]
            if key not in tables:
                tables[key] = automaton(*key)
            tab,start = tables[key]
            chars = [2 if y==x else int(blue(x,y)) if y in h else -1 for y in range(8)]
            entries.append((chars,tab,start))
    with open(path("dfa"),"wb") as f:
        np.array([len(entries)],np.int32).tofile(f)
        for d,tab,start in entries:
            np.array(d+[len(tab),start],np.int32).tofile(f)
            tab.tofile(f)
    print("projection automata",[(k,len(v[0])) for k,v in tables.items()],flush=True)
    with open(path("s.cpp"),"w") as f:
        f.write(source)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",path("s.cpp"),"-o",path("s")],check=True)
    for depth,seconds in ((13,15),(16,25),(32,155)):
        r=subprocess.run([path("s"),path("dfa"),str(depth),"99999999999",str(seconds)],
                         capture_output=True,text=True,check=True)
        print(r.stdout.strip(),flush=True)
        if "FULL " in r.stdout or (depth<32 and r.stdout.split()[-1]=="0" and "EXHAUSTED" in r.stdout):
            break
```
