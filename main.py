import json as j,os,random as R,urllib.request as r
E=os.environ['MAKEFUN_ENV_URL']
T=10**5;I=T+1
Q=0xf0f0f0f;G=Q<<4
def H(d,x):
 a,b=(3,4,5,4)[d],(4,5,4,3)[d];f=0x1010101<<7*(d&1);x&=~f
 return(((x&Q)<<a|(x&G)<<b)%2**32 if d<2 else((x&Q)>>a|(x&G)>>b))
A=[-1]*128
MB=[-1,8,4,8,0,0,0,-1,1,5,5,2,4,7,7,3,6,10,10,7,11,14,14,10,15,16,16,16,0,0,0,-1];KB=[-6,0,3,-3,0,6,3,-3,0,6,9,3,6,12,9,3,3,9,12,6,3,9,6,0,-3,3,6,0,-3,3,0,-6]
for q in range(32):
 for d in range(4):A[q*4+d]=H(d,1<<q).bit_length()-1
X=(15<<28,15);D=((0,1),(2,3));z=0
W=R.Random(7)
K=[W.getrandbits(64)for _ in range(299)]
O=K[128]
TT={};ST=[0,12000,0];BM=0;A1=[0]*256;A2=[0]*256
def J(a,b,c,d,e,f,g,h):
 n=False
 for i in d:
  o=A[b*4+i];l=A[o*4+i]if o>=0 else-1
  if l<0 or(e>>l)&1 or not(f>>o)&1:continue
  n=True
  t=g|1<<o
  h.append(a|l<<5|1024|t<<11)if not c and(z>>l)&1 else J(a,l,c,d,e&~(1<<o),f&~(1<<o),t,h)
 if not n and g:h.append(a|b<<5|g<<11)
def gn(b,w,k,e):
 global z
 u,t=((b,w),(w,b))[e]
 o=u|t;z=X[e];v=[];c=0;P=((u&~k,D[e],1),(u&k,(0,1,2,3),0))
 for n,ds,_ in P:
  for d in ds:
   y=H(d,H(d,n)&t)&~o
   if y:c|=H(3-d,H(3-d,y))
 a=c&u
 while a:
  p=a&-a;a^=p;q=p.bit_length()-1;c=(k>>q)&1
  J(q,q,c,(0,1,2,3)if c else D[e],o^p,t,0,v)
 if v:return v
 for n,ds,cr in P:
  for d in ds:
   y=H(d,n)&~o
   while y:
    p=y&-y;y^=p;q=p.bit_length()-1;m=A[q*4+3-d]|q<<5|(1024 if cr and(z>>q)&1 else 0)
    v.append(m)
 return v
def pp(t):
 a=t.split();b=w=k=0
 for i,ch in enumerate(a[0]):b|=(ch in'bB')<<i;w|=(ch in'wW')<<i;k|=(ch in'BW')<<i
 return b,w,k,a[1]>'b',int(a[2])
def mk(b,w,k,e,h,m,mt,ps):
 f=m&31;t=(m>>5)&31;cr=(m>>10)&1;cs=m>>11;wk=(k>>f)&1;nk=wk|cr;sg=1-2*e
 nh=h;nm=mt;ns=ps;c=cs
 while c:
  l=c&-c;c^=l;q=l.bit_length()-1;ck=(k>>q)&1;nh^=K[(2-2*e+ck)*32+q]
  nm+=sg*(100+30*ck);ns+=sg*(MB,KB)[ck][(31-q,q)[e]]
 nh^=K[(e*2+wk)*32+f]^K[(e*2+nk)*32+t]^O
 nm+=sg*30*cr;ns+=sg*((MB,KB)[nk][(t,31-t)[e]]-(MB,KB)[wk][(f,31-f)[e]])
 u=(1<<f)|(1<<t)
 nb,nw=(b^u,w&~cs)if e==0 else(b&~cs,w^u)
 nk2=(k&~cs)^(u if wk else(1<<t)if nk else 0)
 return nb,nw,nk2,nh,nm,ns
def sc(b,w,k,e,d,al,be,py,h,q,mt,ps):
 global BM,BS
 ST[0]+=1
 if ST[0]>=ST[1]:ST[2]=1;return 0
 if q>=40:return 0
 v=gn(b,w,k,e)
 if not v:return-T+py
 if d<=0 and not v[0]>>11:
  n=(b|w).bit_count();t=mt+ps+int(mt*(24-n)/96);return t*(1-2*e)
 s,dd,fl,tm=TT.get(h,(0,0,0,0))
 if dd>=d and(fl==1 or(fl==2 and s>=be)or(fl==3 and s<=al)):return s
 v.sort(key=lambda m:(m==tm,m in(A1[py],A2[py]),(m>>11).bit_count()),reverse=True)
 bs=-I;bm=v[0];a0=al
 for i,m in enumerate(v):
  nb,nw,nk,nh,nm,ns=mk(b,w,k,e,h,m,mt,ps)
  nq=0 if m>>11 else q+1
  y=d-1;u=i and d>1
  if u:
   s=-sc(nb,nw,nk,e^1,y-2*(i-1 and d-2 and m>>10<1),-al-1,-al,py+1,nh,nq,nm,ns)
   if ST[2]:return 0
  if not u or s>al:s=-sc(nb,nw,nk,e^1,y,-be,-al,py+1,nh,nq,nm,ns)
  if ST[2]:return 0
  if s>bs:bs=s;bm=m
  if s>al:al=s
  if al>=be:A2[py]=A1[py];A1[py]=m;break
 TT[h]=(bs,d,1+(bs>=be)+2*(bs<=a0),bm)
 if py==0:BM=bm
 return bs
def rt(b,w,k,e,q):
 global BM,BS
 v=gn(b,w,k,e)
 if len(v)<2:return v[0] if v else 0
 h=0;a=0;c=0
 for m,sg in((b,1),(w,-1)):
  while m:
   l=m&-m;m^=l;qq=l.bit_length()-1;ck=(k>>qq)&1
   h^=K[(1-sg+ck)*32+qq];a+=sg*(100+30*ck);c+=sg*(MB,KB)[ck][(31-qq,qq)[sg>0]]
 if e:h^=O
 BM=v[0];ST[0]=0;TT.clear()
 for d in range(1,65):
  ST[2]=0;sc(b,w,k,e,d,-I,I,0,h,q,a,c)
  if ST[2]:break
 return BM
def me(m,lg):
 f=m&31;t=(m>>5)&31;c=m>>11
 for s in lg:
  x=[(ord(r)-49)*4+((ord(f2)-97)>>1)for f2,r in zip(s[::2],s[1::2])]
  if x[0]!=f or x[-1]!=t:continue
  d=0
  for a,b in zip(x,x[1:]):
   if abs(b-a)>5:d|=1<<((a+b)//2+((a>>2)&1))
  if d==c:return s
 return lg[0]
def po(p,bo):
 try:
  with r.urlopen(E+p,j.dumps(bo).encode())as v:return j.load(v)
 except:return None
while(g:=po('/game',{}))and g['status']!='done':
 N=g['game'];V={'game':N}
 while g['status']=='your_move':
  b,w,k,e,q=pp(g['position']);L=g['legal_moves']
  m=rt(b,w,k,e,q)
  mv=me(m,L)
  n=po('/move',V|{'move':mv})or po('/move',V|{'move':L[0]})
  if n is None:
   po('/resign',V);break
  g=n
