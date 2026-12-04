```python
import base64, zlib, tempfile, subprocess, time, struct, hashlib
from pathlib import Path
from bisect import bisect_left
from collections import Counter
from itertools import product
from math import isqrt

packed = 'c-qZZ?Gl6_2u$exA2}-RZt~6#5JmT2lMd{<0&ZIbCjdNf2Jms%k%$NbM&u_*M5rXBxxfpGtXp!*{zbPq@_Z3_Yl;4Mdaz>YJ#xFa!@;W@Esc$6R}<RwM9Z=j>!_>`lkO4pT*lkt>-UZzF;mLJrQK6(pzD7k;N$i6silffK5^PT0=-Te&Jih0DVzdt?^B}B3>79XdHmMSRaat+7M^c8X&800%cOcUj;9J}zP2N#&NZflFVw=<4!7cV0}1<iOW#p}KWqS)vV2!V`=*MShlf0q<M;c*{q8>j2Io3L'
rec = bytearray(zlib.decompress(base64.b85decode(packed)))
assert len(rec) == 4103 and rec.count(255) == 36
n, last = 8205, 4098
ends = [n-p for p in range(n,4102,-1) if all(p%q for q in range(2,isqrt(p)+1))]
src = r'''
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <vector>
using namespace std;
constexpr int N=8205;
int t;
signed char word[4103], digits5[243][5];
vector<int> ends;
struct XY { int x,y; };
void put(int code,int d,signed char* dst) {
    while(d>=5) {
        memcpy(dst,digits5[code%243],5); code/=243; dst+=5; d-=5;
    }
    if(d) memcpy(dst,digits5[code],d);
}
struct Join {
    int p,w,d,a,b,off,mask;
    bool direct;
    long double nextEst;
    unsigned long long count=0;
    vector<XY> c,L,U;
    vector<int> head,link,key;
    XY plus(XY x,XY y) const {
        x.x+=y.x; x.y+=y.y;
        x.x-=p*(x.x>=p); x.y-=p*(x.y>=p);
        return x;
    }
    XY minus(XY x,XY y) const {
        x.x-=y.x; x.y-=y.y;
        x.x+=p*(x.x<0); x.y+=p*(x.y<0);
        return x;
    }
    vector<XY> sums(int first,int len) const {
        vector<XY> v(1,XY{0,0});
        for(int i=0;i<len;i++) {
            int m=v.size(); v.resize(3*m);
            for(int j=0;j<m;j++) {
                XY z=v[j], u=c[first+i];
                v[j]=minus(z,u); v[j+m]=z; v[j+2*m]=plus(z,u);
            }
        }
        return v;
    }
    Join(int r,int width,long double est): p(N-r),w(width),d(r-t+1-w),c(r-t+1) {
        assert(d>=0 && r<p);
        vector<int> inv(r+1);
        inv[1]=1;
        for(int k=2;k<=r;k++) inv[k]=p-(p/k)*inv[p%k]%p;
        int x=1,y=0;
        for(int k=1;k<=r;k++) {
            x=(p-1LL*x*(N-k+1)*inv[k]%p)%p;
            y=k==1 ? p-1 : (p-1LL*y*(N-k)*inv[k-1]%p)%p;
            if(k>=t) c[k-t]={x,y};
        }
        long double best=1e100L; b=0;
        for(int j=0;j<=min(d,15);j++) {
            long double cost=powl(3,j)+est*powl(3,d-j);
            if(cost<best) { best=cost; b=j; }
        }
        a=d-b; off=w+a;
        assert(a<=19);
        nextEst=max(1.L,est*powl(3,d)/(p*p));
        L=sums(w,a/2); U=sums(w+a/2,a-a/2);
        auto R=sums(off,b/2), V=sums(off+b/2,b-b/2);
        int sz=R.size()*V.size(), buckets=1;
        while(buckets<sz) buckets*=2;
        direct=p*p<=3LL*sz; mask=buckets-1;
        head.assign(direct?p*p:buckets,-1); link.resize(sz);
        if(!direct) key.resize(sz);
        int id=0;
        for(XY v:V) for(XY u:R) {
            XY z=plus(u,v); int k=z.x*p+z.y;
            int h=direct?k:(k&mask);
            link[id]=head[h]; head[h]=id;
            if(!direct) key[id]=k;
            id++;
        }
    }
};
vector<unique_ptr<Join>> tables;
void walk_joins(int j,int w,long double est) {
    if(j==(int)ends.size()) {
        printf("TAIL ");
        for(int i=0;i<w;i++) putchar('1'+word[i]);
        putchar('\n');
        return;
    }
    if(!tables[j]) tables[j]=make_unique<Join>(ends[j],w,est);
    Join &z=*tables[j];
    assert(w==z.w);
    int sx=0,sy=0;
    for(int i=0;i<w;i++) {sx+=word[i]*z.c[i].x; sy+=word[i]*z.c[i].y;}
    XY need={(-sx%z.p+z.p)%z.p,(-sy%z.p+z.p)%z.p};
    int left=0;
    for(XY v:z.U) {
        XY need2=z.minus(need,v);
        for(XY u:z.L) {
            XY need3=z.minus(need2,u); int k=need3.x*z.p+need3.y;
            bool first=true;
            for(int i=z.head[z.direct?k:(k&z.mask)];i>=0;i=z.link[i]) {
                if(!z.direct && z.key[i]!=k) continue;
                if(first) {put(left,z.a,word+w); first=false;}
                put(i,z.b,word+z.off);
                z.count++;
                walk_joins(j+1,w+z.d,z.nextEst);
            }
            left++;
        }
    }
}
int main(int argc,char**argv){
    t=atoi(argv[1]);
    for(int j=2;j<argc;j++) ends.push_back(atoi(argv[j]));
    tables.resize(ends.size());
    for(int j=0;j<243;j++) {
        int x=j;
        for(int k=0;k<5;k++) {digits5[j][k]=x%3-1; x/=3;}
    }
    word[0]=1; walk_joins(0,1,1.L);
    printf("COUNTS");
    for(auto &z:tables) {if(!z) break; printf(" %llu",z->count);}
    putchar('\n');
}
'''
B,H=[1],[0]
for k in range(1,last+1):
    B.append(-B[-1]*(n-k+1)//k)
    H.append(B[k]*k*(n-k)//(n*(n-1)))
start=time.monotonic()
hits=[]
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/'join.cpp'; exe=Path(tmp)/'join'
    f.write_text(src)
    subprocess.run(['g++','-std=c++17','-O3',str(f),'-o',str(exe)],check=True)
    hard=[t for t,v in enumerate(rec) if v==255]
    controls=[59,814,3882,4079,4095,4096,4097,4098]
    for t in controls+hard:
        budget=min(95,265-(time.monotonic()-start))
        if budget<2: break
        j0=bisect_left(ends,t)
        tic=time.monotonic()
        try:
            run=subprocess.run([str(exe),str(t),*map(str,ends[j0:])],
                               capture_output=True,text=True,timeout=budget,check=True)
        except subprocess.TimeoutExpired:
            print("DEFER timeout",t,flush=True)
            continue
        lines=run.stdout.splitlines()
        assert lines[-1].split()[0]=='COUNTS'
        counts=list(map(int,lines[-1].split()[1:]))
        if counts and counts[-1]==0:
            assert len(lines)==1 and 0 not in counts[:-1]
            new=len(counts)
            detail=('empty prime',n-ends[j0+new-1])
        else:
            assert len(counts)==len(ends)-j0
            assert len(lines)-1==(counts[-1] if counts else 1)
            checked=z0=z02=0
            for line in lines[:-1]:
                assert line.startswith('TAIL ')
                s=[int(x)-1 for x in line[5:]]
                assert s[0]==1 and all(abs(x)<=1 for x in s)
                for e in product((-1,0,1),repeat=last-t+1-len(s)):
                    v=s+list(e); checked+=1
                    if sum(x*y for x,y in zip(v,B[t:]))!=0: continue
                    z0+=1
                    if sum(x*y for x,y in zip(v,H[t:]))==0:
                        z02+=1; hits.append((t,v))
            new=254; detail=('exact',checked,z0,z02)
        if t in controls: assert rec[t]==new
        rec[t]=new
        print(t,counts,detail,round(time.monotonic()-tic,2),flush=True)
print('totals',sorted(Counter(rec[15:last+1]).items()),'integer hits',hits)
print('remaining',[t for t,v in enumerate(rec) if v==255])
print('record_z85',base64.b85encode(zlib.compress(rec,9)).decode())
if 255 not in rec:
    cert=[0 if not v else 8209 if v==254 else n-ends[bisect_left(ends,t)+v-1]
          for t,v in enumerate(rec)]
    print('first-empty-prime LE16 sha256',hashlib.sha256(struct.pack('<4103H',*cert)).hexdigest())
print('seconds',round(time.monotonic()-start,2))
```
