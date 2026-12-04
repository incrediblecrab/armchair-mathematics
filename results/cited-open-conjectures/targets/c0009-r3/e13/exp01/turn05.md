```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as C
import subprocess

# Degree 16: enumerate ordered outsider types, not 28-vertex colorings
# up front. A prefix is an induced subproblem with all 16 neighbors
# retained. Never identify the two ends of the original linear order.
src = r"""
#include <stdint.h>
#include <string.h>
typedef uint32_t U;
typedef uint64_t Q;
#define B(i) (1u<<(i))
#define pc(x) __builtin_popcount(x)
#define ct(x) __builtin_ctz(x)
static int max(int a,int b){return a>b?a:b;}
static int min(int a,int b){return a<b?a:b;}
static void edge(U *m,int i,int j){m[i]|=B(j);m[j]|=B(i);}
static char W[17]; static int T,typ[11],cap[36],used[36],out[28];
static Q stat[10],limit;
void setup(const char *w,int t){memcpy(W,w,17);T=t;}
static int init(int m,U *r,U *b,U *classes){
    int id[28],k[11],p=0;
    for(int g=0;g<=17;g++){
        for(int z=0;z<m;z++)if(typ[z]/2==g){
            id[p++]=-2-z;k[z]=g<=16-T?T+g:g-(17-T);
        }
        if(g<=16)id[p++]=g<16-T?T+g:(g==16-T?-1:g-(17-T));
    }
    classes[0]=classes[1]=0;
    for(int i=0;i<p;i++){
        int a=id[i];
        if(a>=0)classes[W[a]=='B']|=B(i);
        for(int j=0;j<i;j++){
            int h=min(a,id[j]),z=max(a,id[j]);
            if(h>=0){if(W[h]!='A'||W[z]!='B')edge(r,i,j);}
            else if(h==-1)edge(b,i,j);
            else if(z==-1)edge(r,i,j);
            else if(z>=0 && ((z<k[-2-h])==(typ[-2-h]&1)))edge(r,i,j);
        }
    }
    return p;
}
static int path(int n,U *r,U *b,int force){
    unsigned char I[28][28][2],row[28]={0},col[28]={0};int ch=0;
    for(int h=1;h<n;h++)for(int i=0,j=h;j<n;i++,j++){
        int a=1+col[j],z=1+row[i];
        I[i][j][0]=a;I[i][j][1]=z;
        if(r[i]&B(j)){
            if(max(a,z)>=8)return -1;
            row[i]=max(row[i],a);col[j]=max(col[j],z);
        }
    }
    if(!force)return 0;
    memset(row,0,sizeof(row));memset(col,0,sizeof(col));
    for(int h=n-1;h>=1;h--)for(int i=0,j=h;j<n;i++,j++){
        int a=1+row[i],z=1+col[j];
        if(!(b[i]&B(j)) && max(a+I[i][j][0],z+I[i][j][1])>=9){
            if(r[i]&B(j))return -1;
            edge(b,i,j);ch=1;
        }
        if(r[i]&B(j)){
            row[i]=max(row[i],z);col[j]=max(col[j],a);
        }
    }
    return ch;
}
int core(void){
    U r[28]={0},b[28]={0},cl[2];init(0,r,b,cl);
    return path(17,r,b,0)>=0;
}
static int closeg(int n,U *r,U *b,U *cl){
    U all=B(n)-1;
    for(;;){
        int ch=path(n,r,b,1);if(ch<0)return 0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            U com=b[i]&b[j];if(!com)continue;
            U in=B(j)-B(i+1),ext=all&~(in|B(i)|B(j));
            if((com&in)&&(com&ext))return 0;
            U side=(com&in)?ext:in;
            U s=b[i]&side&~r[j],z=b[j]&side&~r[i];
            if(s||z)ch=1;
            while(s){int u=ct(s);s&=s-1;edge(r,j,u);}
            while(z){int u=ct(z);z&=z-1;edge(r,i,u);}
        }
        int sum=16*(28-n);
        for(int i=0;i<n;i++){
            if((b[i]&r[i])||pc(b[i])>16)return 0;
            sum+=min(16,27-pc(r[i]));
            for(int c=0;c<2;c++)if(!(cl[c]&B(i)) && !(cl[c]&b[i])){
                U opts=cl[c]&~r[i];
                if(!opts)return 0;
                if(!(opts&(opts-1))){edge(b,i,ct(opts));ch=1;}
            }
        }
        if(sum<420)return 0;
        for(int i=0;i<n;i++){
            U f=all&~(B(i)|r[i]|b[i]);
            if(!f)continue;
            U *dst=0;
            if(pc(b[i])==16)dst=r;
            else if(sum==420 && 27-pc(r[i])<=16)dst=b;
            if(dst){
                ch=1;while(f){int j=ct(f);f&=f-1;edge(dst,i,j);}
            }
        }
        if(!ch)return 1;
    }
}
static int feasible(int m){
    U r[28]={0},b[28]={0},cl[2];int n=init(m,r,b,cl);
    return closeg(n,r,b,cl);
}
/* Color search on a fully placed layout. Every UNKNOWN branches both
   ways; no conflict budget is ever interpreted as infeasibility. */
static int color(U *r,U *b,U *cl){
    if(++stat[4]+stat[0]>limit)return -1;
    if(!closeg(28,r,b,cl))return 0;
    int a=-1,z=-1,best=-1;
    for(int i=0;i<28;i++)for(int j=i+1;j<28;j++)
        if(!((r[i]|b[i])&B(j))){
            int score=pc(b[i]&b[j])*3+pc(b[i])+pc(b[j])+pc(r[i])+pc(r[j]);
            if(score>best){a=i;z=j;best=score;}
        }
    if(a<0){for(int i=0;i<28;i++)out[i]=b[i];return 1;}
    U rr[28],bb[28];memcpy(rr,r,sizeof(rr));memcpy(bb,b,sizeof(bb));
    edge(bb,a,z);int x=color(rr,bb,cl);
    if(x)return x;
    edge(r,a,z);return color(r,b,cl);
}
static int visit(int m,int g){
    if(++stat[0]+stat[4]>limit)return -1;
    U r[28]={0},b[28]={0},cl[2];int n=init(m,r,b,cl);
    if(!closeg(n,r,b,cl)){stat[1]++;return 0;}
    if(m==11){stat[3]++;return color(r,b,cl);}
    int budget=0;
    for(int u=2*g;u<36;u++)budget+=cap[u]-used[u];
    if(budget<11-m){stat[2]++;return 0;}
    for(int u=2*g;u<36;u++){
        if(used[u]>=cap[u])continue;
        typ[m]=u;used[u]++;
        int x=visit(m+1,u/2);
        used[u]--;if(x)return x;
    }
    return 0;
}
int run(Q lim,Q *s,int *blue){
    limit=lim;memset(stat,0,sizeof(stat));memset(used,0,sizeof(used));
    for(int u=0;u<36;u++){
        int m=0;
        while(m<11){typ[m]=u;if(!feasible(m+1))break;m++;}
        cap[u]=m;
    }
    int x=visit(0,0);
    memcpy(s,stat,sizeof(stat));if(x==1)memcpy(blue,out,sizeof(out));
    return x;
}
"""
def certify(rows):
    edges=[(i,j) for i,j in combinations(range(28),2) if rows[i]>>j&1]
    M=[[False]*28 for _ in range(28)]
    for i,j in edges:M[i][j]=M[j][i]=True
    a=b=c=n=0
    for i,j,k,l,m,o,p,q,r in combinations(range(28),9):
        n+=1
        a+=not(M[i][r] or M[r][j] or M[j][q] or M[q][k] or M[k][p] or M[p][l] or M[l][o] or M[o][m])
        b+=not(M[r][i] or M[i][q] or M[q][j] or M[j][p] or M[p][k] or M[k][o] or M[o][l] or M[l][m])
    for i,j,k,l in combinations(range(28),4):
        c+=M[i][j] and M[j][k] and M[k][l] and M[l][i]
    print("ORDERED BLUE EDGES",edges,"9-sets",n,"4-sets",20475,
          "identity/reflection/perimeters",a,b,c,flush=True)
    assert (n,a,b,c)==(6906900,0,0,0)

with TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"s.c").write_text(src)
    subprocess.run(["cc","-O3","-shared","-fPIC",str(p/"s.c"),"-o",str(p/"s.so")],check=True)
    lib=C.CDLL(str(p/"s.so"))
    lib.setup.argtypes=[C.c_char_p,C.c_int]
    lib.run.argtypes=[C.c_uint64,C.POINTER(C.c_uint64),C.POINTER(C.c_int)]
    jobs=[]
    for aa in combinations(range(16),8):
        if any(a>2*i for i,a in enumerate(aa)):continue
        w=bytes(65 if i in aa else 66 for i in range(16))
        for t in range(17):
            lib.setup(w,t)
            if lib.core():jobs.append((w,t))
    assert len(jobs)==209
    # Mix cut values so an unfinished tranche is not just endpoint cuts.
    jobs.sort(key=lambda z:sha256(z[0]+bytes([z[1]])).digest())
    start=monotonic();done={};attempts=Counter();digest=sha256()
    for lim in (4500,35000,250000,2000000):
        pending=[j for j in jobs if j not in done]
        tranche=Counter()
        for w,t in pending:
            if monotonic()-start>235:break
            lib.setup(w,t);s=(C.c_uint64*10)();blue=(C.c_int*28)()
            ret=lib.run(lim,s,blue)
            attempts[ret]+=1;tranche[ret]+=1
            if ret==1:
                print("anchor word/cut",w,t,flush=True)
                certify(blue)
                raise SystemExit
            if ret==0:
                done[w,t]=list(s)[:5]
                digest.update(w+bytes([t])+(",".join(map(str,s[:5]))+"\n").encode())
        print("budget",lim,"tranche statuses",dict(tranche),"completed",len(done),
              "completed stats [prefixes,closure failures,capacity failures,full layouts,color nodes]",
              [sum(s[i] for s in done.values()) for i in range(5)],
              "seconds",round(monotonic()-start,1),flush=True)
        if len(done)==209 or monotonic()-start>235:break
    print("completed tree-count digest",digest.hexdigest())
    print("remaining word/cuts",[(w.decode(),t) for w,t in jobs if (w,t) not in done])
```
