```python
import itertools as it
import math
import subprocess
import tempfile
import time
from collections import Counter
from functools import lru_cache
from pathlib import Path
import numpy as np

# Self-contained: the 15-site affine representatives from turn 1.
R = [32767,81919,204799,219135,462847,464895,472063,472959,474975,505719,
     515447,989055,996223,997215,1021815,1023351,1513343,1521503,1522047,
     1523039,1544031,1547639,1566551,1808343,2070359,2074455,18299231,
     25659255,136025943,143099767]
planes = sorted({tuple(sorted((a,b,a^b))) for a,b in it.combinations(range(1,32),2)})
maps = []
for a,b,_ in planes:
    basis = [0,a,b,a^b]
    for v in (1,2,4,8,16):
        if v not in basis:
            basis += [v^u for u in basis]
    maps.append([basis.index(x) for x in range(32)])

raw = np.arange(65536,dtype=np.uint32)
norm = raw.astype(np.uint16)
for k,low in [(1,0x5555),(2,0x3333),(4,0x0f0f),(8,0xff)]:
    norm = np.minimum(norm,norm[((raw&low)<<k)|((raw>>k)&low)])
cols = np.array([(a,b,c,d) for a,b in it.permutations((1,2,3),2)
                 for c in range(4,16) for d in range(4,16) if (c^d)>=4],
                dtype=np.uint16)
assert len(cols)==576
bit = np.zeros((16,576),dtype=np.uint16)
for x in range(16):
    v = np.zeros(576,dtype=np.uint16)
    for j in range(4):
        if x>>j&1: v ^= cols[:,j]
    bit[x] = np.left_shift(np.uint16(1),v)
@lru_cache(None)
def images(a):
    t = np.zeros(576,dtype=np.uint16)
    for x in range(16):
        if a>>x&1: t |= bit[x]
    return norm[t]
@lru_cache(None)
def halfkey(a,b):
    u,v = images(a),images(b)
    lo = int(u.min())
    return lo,int(v[u==lo].min())
def cuts(s):
    for f in range(4,32,4):
        j = (f&-f).bit_length()-1
        a = [0,0]
        u = s
        while u:
            t = u&-u; u ^= t
            x = t.bit_length()-1
            y = (x&((1<<j)-1)) | ((x>>(j+1))<<j)
            a[(x&f).bit_count()%2] |= 1<<y
        a,b = map(int,norm[a])
        yield a,b
        yield b,a
@lru_cache(None)
def canon(s):
    lo,hi = min(halfkey(a,b) for a,b in cuts(s))
    return lo | (hi<<16)
H = sorted({canon(sum(1<<p[x] for x in range(32) if r>>x&1))
            for r in R for p in maps})
assert len(H)==739

# Size of each orbit for the ACTUAL fixed K={0,1,2,3}.
ntrans = np.bincount(norm,minlength=65536)
def orbit(h):
    a0,b0 = map(int,norm[[h&65535,h>>16]])
    nl = sum(int(np.count_nonzero((images(a)==a0)&(images(b)==b0))) for a,b in cuts(h))
    aut = nl * (16//int(ntrans[a0])) * (16//int(ntrans[b0]))
    order = 14*576*256
    assert aut and order%aut==0
    return order//aut
weights = {h:orbit(h) for h in H}
assert sum(weights.values())==math.comb(32,15)

def early(s):
    sites = [x for x in range(32) if s>>x&1]
    M = [sum((s>>(x^d))&1 for x in sites)//2 for d in range(4)]
    if max(M[1:])>=6: return True
    for q in it.combinations(sites,4):
        d = q[0]^q[1]^q[2]^q[3]
        if 1<=d<=3 and M[d]-sum((s>>(v^d))&1 for v in q)>=5: return True
    return False

cases = []
for m in (3,4):
    for h in H:
        s = h if m==4 else h^0xffffffff
        if not early(s): cases.append((m,s,weights[h]))
assert Counter(m for m,s,w in cases)=={3:127,4:524}

cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
int C[37][6], m,B,sites[23],put[4],cnt[32],M[4];
U sm[32];
vector<unsigned char> pass[5];
int hist[12],ex[2][4],exM[2][3],seen[2];
int ix(U b){return __builtin_ctz(b);}
U bit(int x){return U(1)<<x;}

int matching(U avail,int d,U *p){
    int n=0;
    while(avail){
        U b=avail&-avail;
        int x=sites[ix(b)];
        avail^=b;
        U q=avail&sm[x^d];
        if(!q){avail&=~sm[x];continue;}
        U a=q&-q;
        avail^=a;p[n++]=a|b;
    }
    return n;
}
bool four(U mask,int r){
    int s[9],n=0;
    while(mask){s[n++]=sites[ix(mask)];mask&=mask-1;}
    if(n<4)return false;
    U sums=bit(s[0]^s[1]);
    for(int j=2;j<n-1;j++){
        for(int k=j+1;k<n;k++)if(sums&bit(r^s[j]^s[k]))return true;
        for(int i=0;i<j;i++)sums|=bit(s[i]^s[j]);
    }
    return false;
}
bool finish(U avail,int d){
    for(int e=0;e<4;e++){
        if(M[e]<2 || (e==d && M[d]<7))continue;
        U p[11];
        int n=matching(avail,e,p);
        for(int i=1;i<n;i++)for(int j=0;j<i;j++)
            if(four(avail^p[i]^p[j],d^e))return true;
    }
    return false;
}
bool five(U avail,int d,const U *p,int n,int need){
    if(!need)return finish(avail,d);
    for(int i=0;i<=n-need;i++)
        if(five(avail^p[i],d,p+i+1,n-i-1,need-1))return true;
    return false;
}
bool full(int l){
    U all=bit(B+2*l)-1;
    M[0]=l;
    for(int d=1;d<4;d++)if(M[d]>=5){
        U p[11];int n=matching(all,d,p);
        assert(n==M[d]);
        if(five(all,d,p,n,5))return true;
    }
    return false;
}
int rankof(int l,int skip){
    int r=0,j=0;
    for(int i=0;i<l;i++)if(i!=skip){r+=C[put[i]+j][j+1];j++;}
    return r;
}
void placements(int l,int pos,int start){
    if(pos<l){
        int i=B+2*pos;
        U b=3u<<i;
        for(int x=start;x<32;x++){
            int delta[4];
            for(int d=1;d<4;d++){
                delta[d]=min(cnt[x]+2,cnt[x^d])-min(cnt[x],cnt[x^d]);
                M[d]+=delta[d];
            }
            cnt[x]+=2;sm[x]|=b;
            sites[i]=sites[i+1]=put[pos]=x;
            placements(l,pos+1,x);
            cnt[x]-=2;sm[x]^=b;
            for(int d=1;d<4;d++)M[d]-=delta[d];
        }
        return;
    }
    bool ok=false;
    for(int i=0;i<l&&!ok;i++)ok=pass[l-1][rankof(l,i)];
    if(!ok)ok=full(l);
    if(!ok && l==m){
        int mx=max({M[1],M[2],M[3]});
        hist[mx]++;
        int k=(mx>=5);
        if(!seen[k]++){
            copy(put,put+m,ex[k]);copy(M+1,M+4,exM[k]);
        }
    }
    pass[l][rankof(l,-1)]=ok;
}
int main(){
    for(int i=0;i<37;i++){
        C[i][0]=1;
        for(int j=1;j<=5&&j<=i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    int id;unsigned long long h;
    while(cin>>id>>m>>h){
        B=0;fill(cnt,cnt+32,0);fill(sm,sm+32,0);fill(M,M+4,0);
        fill(hist,hist+12,0);fill(seen,seen+2,0);
        for(int x=0;x<32;x++)if((h>>x)&1){sites[B]=x;sm[x]=bit(B++);cnt[x]=1;}
        for(int d=1;d<4;d++)for(int x=0;x<32;x++)if(x<(x^d))M[d]+=min(cnt[x],cnt[x^d]);
        assert(B==23-2*m);
        for(int l=0;l<=m;l++)pass[l].assign(C[31+l][l],0);
        for(int l=1;l<=m;l++)if(B+2*l>=18)placements(l,0,0);
        int bad=0;for(int x:hist)bad+=x;
        assert(count(pass[m].begin(),pass[m].end(),0)==bad);
        cout<<id;
        for(int x:hist)cout<<" "<<x;
        for(int k=0;k<2;k++){
            cout<<" "<<(seen[k]>0);
            if(seen[k]){for(int j=0;j<m;j++)cout<<" "<<ex[k][j];for(int x:exM[k])cout<<" "<<x;}
        }
        cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    path = Path(td)
    (path/"p.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"p.cpp"),"-o",str(path/"p")],check=True)
    data = "".join(f"{i} {m} {h}\n" for i,(m,h,w) in enumerate(cases))
    start = time.monotonic()
    with (path/"out").open("w") as out:
        try:
            subprocess.run([str(path/"p")],input=data,text=True,stdout=out,timeout=235,check=True)
        except subprocess.TimeoutExpired:
            print("time slice exhausted")
    rows = [list(map(int,l.split())) for l in (path/"out").read_text().splitlines()]
print("finished",len(rows),"of",len(cases),"in",round(time.monotonic()-start,2),"seconds")
for m in (3,4):
    rawhist,weighted = Counter(),Counter()
    examples = {}
    t = wtot = touched = norb = 0
    for row in rows:
        i = row[0]; mm,s,w = cases[i]
        if m!=mm: continue
        norb += 1
        p = math.comb(31+m,m)
        t += p; wtot += p*w
        touched += any(row[1:13])
        for mx,n in enumerate(row[1:13]):
            if n: rawhist[mx]+=n; weighted[mx]+=n*w
        j = 13
        for k in range(2):
            has = row[j]; j += 1
            if has:
                examples.setdefault(k,(s,row[j:j+m],row[j+m:j+m+3]))
                j += m+3
        assert j==len(row)
    print("m",m,"full-search orbits",norb,"with misses",touched,
          "placements searched (raw, labelled fixed K)",(t,wtot))
    print("miss hist by max nonzero K-matching: raw",sorted(rawhist.items()),
          "labelled",sorted(weighted.items()))
    print("all labelled profiles including early screens:",math.comb(32,23-2*m)*math.comb(31+m,m))
    print("examples (residual bitmask, doubled sites, M1 M2 M3):",examples)
```
