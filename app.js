{
const $=i=>document.getElementById(i),au=$('au'),dlg=$('dlg');
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const mm=s=>{s=Math.max(0,Math.floor(s||0));return Math.floor(s/60)+':'+String(s%60).padStart(2,'0')};
const PLAY='<svg class="i" viewBox="0 0 24 24"><path class="f" d="M7 4v16l13-8z"/></svg>',PAUSE='<svg class="i" viewBox="0 0 24 24"><path class="f" d="M7 5h3v14H7zM14 5h3v14h-3z"/></svg>';
const DOTS='<svg class="i" viewBox="0 0 24 24"><path d="M12 5h.01M12 12h.01M12 19h.01" stroke-width="4"/></svg>';
const REP=o=>'<svg class="i" viewBox="0 0 24 24"><path d="M4 12V9a3 3 0 0 1 3-3h13M17 3l3 3-3 3M20 12v3a3 3 0 0 1-3 3H4M7 21l-3-3 3-3"/>'+(o?'<path d="M11 10.5l1.5-1V15" stroke-width="1.8"/>':'')+'</svg>';

/* ---------- almacenamiento ---------- */
let db=null;
const openDB=()=>new Promise(r=>{try{const q=indexedDB.open('tornamesa',1);
  q.onupgradeneeded=()=>{q.result.createObjectStore('songs',{keyPath:'id'});q.result.createObjectStore('kv')};
  q.onsuccess=()=>r(q.result);q.onerror=q.onblocked=()=>r(null)}catch{r(null)}});
const tx=(st,mode,fn)=>new Promise((ok,no)=>{if(!db)return no(new Error('sin almacenamiento'));try{
  const t=db.transaction(st,mode),q=fn(t.objectStore(st));t.oncomplete=()=>ok(q&&q.result);t.onerror=t.onabort=()=>no(t.error)}catch(e){no(e)}});
const saveKV=()=>tx('kv','readwrite',s=>s.put({lists:S.lists,plays:S.plays,shuf:S.shuf,rep:S.rep,key:S.key},'state')).catch(()=>{});
const bare=s=>{const{url,...o}=s;return o};
const saveSong=s=>tx('songs','readwrite',o=>o.put(bare(s)));

const S={songs:[],lists:[],plays:[],q:[],qi:-1,shuf:false,rep:0,tab:'find',key:'',from:'all',list:null,range:30,lyr:false,sleep:0};
const T=new Map();
const byId=id=>S.songs.find(s=>s.id===id)||T.get(id),cur=()=>byId(S.q[S.qi]);
const own=id=>S.songs.some(s=>s.id===id);
const keep=id=>{const s=byId(id);if(!own(id)){s.added=Date.now();S.songs.push(s)}saveSong(s).catch(()=>say('No se pudo guardar en este navegador.'));return s};

/* ---------- etiquetas ID3 y FLAC ---------- */
const tags=async f=>{const o={};try{
  const h=new Uint8Array(await f.slice(0,10).arrayBuffer()),st=(a,b,c)=>String.fromCharCode(...a.subarray(b,c));
  if(st(h,0,3)==='ID3'&&h[3]>2){
    const sy=(a,p)=>a[p]<<21|a[p+1]<<14|a[p+2]<<7|a[p+3],u4=(a,p)=>(a[p]<<24|a[p+1]<<16|a[p+2]<<8|a[p+3])>>>0;
    let d=new Uint8Array(await f.slice(10,10+sy(h,6)).arrayBuffer());
    if(h[5]&128&&h[3]===3){const r=new Uint8Array(d.length);let j=0;for(let i=0;i<d.length;i++){r[j++]=d[i];if(d[i]===255&&d[i+1]===0)i++}d=r.subarray(0,j)}
    let p=h[5]&64?(h[3]===4?sy(d,0):u4(d,0)+4):0;
    const dec=(a,e)=>new TextDecoder(['windows-1252','utf-16','utf-16be','utf-8'][e]||'utf-8').decode(a);
    const cutZ=(a,e)=>{const w=e===1||e===2?2:1;for(let i=0;i+w<=a.length;i+=w)if(!a[i]&&(w===1||!a[i+1]))return[a.subarray(0,i),a.subarray(i+w)];return[a,a.subarray(a.length)]};
    while(p+10<d.length&&d[p]){const id=st(d,p,p+4),z=h[3]===4?sy(d,p+4):u4(d,p+4);if(!z)break;const a=d.subarray(p+10,p+10+z);p+=10+z;
      const k={TIT2:'title',TPE1:'artist',TALB:'album'}[id];
      if(k)o[k]=dec(a.subarray(1),a[0]).split('\0')[0].trim();
      else if(id==='USLT')o.lyrics=dec(cutZ(a.subarray(4),a[0])[1],a[0]).replace(/\0/g,'').trim();
      else if(id==='APIC'&&!o.cover){const[m,r]=cutZ(a.subarray(1),0);o.cover=new Blob([cutZ(r.subarray(1),a[0])[1]],{type:st(m,0,m.length)||'image/jpeg'})}}
  }else if(st(h,0,4)==='fLaC'){let p=4;for(let g=0;g<64;g++){const b=new DataView(await f.slice(p,p+4).arrayBuffer()),t=b.getUint8(0),z=b.getUint32(0)&0xffffff;
      if((t&127)===4||(t&127)===6){const ab=await f.slice(p+4,p+4+z).arrayBuffer(),v=new DataView(ab),td=new TextDecoder();
        if((t&127)===4){let q=4+v.getUint32(0,true),n=v.getUint32(q,true);q+=4;while(n--){const l=v.getUint32(q,true),s=td.decode(new Uint8Array(ab,q+4,l)),e=s.indexOf('='),k=s.slice(0,e).toLowerCase();q+=4+l;if(['title','artist','album','lyrics'].includes(k)&&!o[k])o[k]=s.slice(e+1)}}
        else{let q=4,l=v.getUint32(q);const m=td.decode(new Uint8Array(ab,q+4,l));q+=4+l;q+=4+v.getUint32(q)+16;l=v.getUint32(q);o.cover=new Blob([new Uint8Array(ab,q+4,l)],{type:m})}}
      p+=4+z;if(t&128)break}}
  }catch{}return o};
const durOf=b=>new Promise(r=>{const a=new Audio(),u=URL.createObjectURL(b),end=v=>{clearTimeout(t);URL.revokeObjectURL(u);r(v)},t=setTimeout(()=>end(0),6000);
  a.preload='metadata';a.onloadedmetadata=()=>end(isFinite(a.duration)?a.duration:0);a.onerror=()=>end(-1);a.src=u});

const say=(t,hold)=>{$('msg').hidden=!t;$('msg').textContent=t||'';clearTimeout(say.t);if(t&&!hold)say.t=setTimeout(()=>say(''),6000)};
const addFiles=async fs=>{let ok=0,bad=0,dup=0,mem=0;
  for(const[i,f]of fs.entries()){say(`Agregando ${i+1} de ${fs.length}…`,1);
    if(S.songs.some(s=>s.file===f.name&&s.size===f.size)){dup++;continue}
    const dur=await durOf(f);if(dur<0){bad++;continue}
    const t=await tags(f),nm=f.name.replace(/\.[^.]+$/,'').replace(/_/g,' '),m=nm.match(/^(.+?)\s+[-–]\s+(.+)$/);
    const s={id:Date.now().toString(36)+Math.random().toString(36).slice(2,7),title:t.title||(m?m[2]:nm),artist:t.artist||(m?m[1]:'Artista desconocido'),album:t.album||'',lyrics:t.lyrics||'',cover:t.cover||null,dur,file:f.name,size:f.size,added:Date.now(),blob:f};
    try{await saveSong(s)}catch{mem++}
    S.songs.push(s);ok++}
  say([ok&&`${ok} ${ok===1?'canción agregada':'canciones agregadas'}.`,dup&&`${dup} ya estaban.`,bad&&`${bad} no se pudieron leer en este celular.`,mem&&`${mem} no se pudieron guardar: sonarán solo hasta que cierres la app.`].filter(Boolean).join(' '));
  try{navigator.storage?.persist?.()}catch{}
  draw()};

/* ---------- carátulas ---------- */
const PAL=[['#ff5a36','#ffc4d0'],['#ffc4d0','#b3203a'],['#f7b23b','#a62a1c'],['#ff8fa8','#5a1020'],['#e8432e','#ffd9a0'],['#b3203a','#ffb199']];
const cv=s=>{if(s.art)return s.art;if(s.cover)return s.url||(s.url=URL.createObjectURL(s.cover));
  let h=0;for(const c of s.album+s.artist+s.title)h=(h*31+c.charCodeAt(0))>>>0;const[a,b]=PAL[h%6],r=h%360;
  const g=[`<circle cx="50" cy="50" r="34" fill="${b}"/><path d="M50 16a34 34 0 0 1 0 68z" fill="${a}" opacity=".5"/>`,`<path d="M0 60Q25 30 50 60T100 60V100H0z" fill="${b}"/><circle cx="68" cy="28" r="14" fill="${b}"/>`,`<path d="M-30 20h160v18H-30zM-30 52h160v18H-30z" fill="${b}"/>`][(h>>>4)%3];
  return'data:image/svg+xml,'+encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100"><path fill="${a}" d="M0 0h100v100H0z"/><g transform="rotate(${r} 50 50)">${g}</g></svg>`)};
const tint=s=>{const im=new Image();im.crossOrigin='anonymous';im.onerror=()=>document.documentElement.style.setProperty('--tint','#7a1f24');im.onload=()=>{if(cur()!==s)return;try{const c=document.createElement('canvas');c.width=c.height=12;const x=c.getContext('2d');x.drawImage(im,0,0,12,12);const d=x.getImageData(0,0,12,12).data;let R=0,G=0,B=0,W=0;
    for(let i=0;i<d.length;i+=4){const w=1+Math.max(d[i],d[i+1],d[i+2])-Math.min(d[i],d[i+1],d[i+2]);R+=d[i]*w;G+=d[i+1]*w;B+=d[i+2]*w;W+=w}
    R/=W;G/=W;B/=W;const k=Math.min(1,68/(.3*R+.59*G+.11*B||1));document.documentElement.style.setProperty('--tint',`rgb(${R*k|0} ${G*k|0} ${B*k|0})`)}catch{}};im.src=cv(s)};

/* ---------- reproducción y escuchas ---------- */
let log=null,heard=0,last=0,dragging=false,src=null,fails=0;
let loaded=null,yt=null,ytOn=false,ytWait=null;
const isYT=()=>cur()?.src==='yt';
const P={get paused(){return isYT()?!ytOn:au.paused},get t(){return isYT()?yt?.getCurrentTime?.()||0:au.currentTime},get d(){const d=isYT()?yt?.getDuration?.():au.duration;return isFinite(d)&&d||cur()?.dur||0},
  seek(v){last=v;isYT()?yt?.seekTo?.(v,true):au.currentTime=v},play(){isYT()?yt?.playVideo?.():au.play().catch(()=>{})},pause(){isYT()?yt?.pauseVideo?.():au.pause()}};
/* reproductor oficial de YouTube: siempre visible mientras suena */
const ytLoad=()=>ytWait||(ytWait=new Promise((ok,no)=>{const go=()=>{yt=new YT.Player('yt',{width:'100%',height:'100%',playerVars:{playsinline:1,rel:0,origin:location.origin},events:{onReady:()=>ok(yt),
    onStateChange:e=>{if(!isYT())return;ytOn=e.data===1||e.data===3;if(e.data===1){fails=0;say('')}if(e.data===0)return next(true);drawMini();drawNow();if(log)saveKV()},
    onAutoplayBlocked:()=>say('Toca el video para que empiece a sonar.'),
    onError:e=>{if(!isYT())return;say(e.data===101||e.data===150?`“${cur().title}” solo se puede ver en YouTube.`:e.data===153?'YouTube no reconoce esta página. Ábrela desde tu enlace de GitHub.':'YouTube no pudo reproducir ese video.');if(e.data!==153&&++fails<3&&S.qi<S.q.length-1)next(true)}}})};
  if(window.YT?.Player)return go();window.onYouTubeIframeAPIReady=go;const c=document.createElement('script');c.src='https://www.youtube.com/iframe_api';c.onerror=()=>{ytWait=null;no(new Error('sin conexión'))};document.head.append(c)}));
const halt=()=>{au.pause();au.removeAttribute('src');try{yt?.stopVideo?.()}catch{}ytOn=false;loaded=null;log=null;$('ytbox').hidden=true;document.body.classList.remove('yt')};
const start=()=>{const s=cur();if(!s)return;halt();heard=0;last=0;loaded=s.id;if(src){URL.revokeObjectURL(src);src=null}
  document.body.classList.toggle('yt',s.src==='yt');$('ytbox').hidden=s.src!=='yt';
  if(s.src==='yt')ytLoad().then(y=>{if(cur()===s)y.loadVideoById(s.vid)}).catch(()=>say('No se pudo conectar con YouTube.'));
  else{au.src=s.src==='au'?`https://api.audius.co/v1/tracks/${s.vid}/stream?app_name=Tornamesa`:src=URL.createObjectURL(s.blob);au.play().catch(()=>{})}
  tint(s);
  if('mediaSession'in navigator)try{navigator.mediaSession.metadata=new MediaMetadata({title:s.title,artist:s.artist,album:s.album,artwork:[{src:cv(s),sizes:'512x512'}]})}catch{}
  draw();drawNow()};
const mix=a=>{for(let i=a.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a};
const playFrom=(ids,id)=>{S.q=S.shuf?[id,...mix(ids.filter(x=>x!==id))]:[...ids];S.qi=S.q.indexOf(id);start()};
const next=auto=>{if(!S.q.length)return;if(auto&&S.rep===2)return start();
  if(S.qi<S.q.length-1)S.qi++;else if(S.rep||!auto)S.qi=0;else return drawNow();start()};
const prev=()=>{if(P.t>4||S.qi<=0)P.seek(0);else{S.qi--;start()}};
const toggle=()=>{if(!cur()){const v=shown();if(v.length)playFrom(v.map(s=>s.id),v[0].id)}else if(loaded!==cur().id)start();else P.paused?P.play():P.pause()};
au.onplay=au.onpause=()=>{drawMini();drawNow();if(log)saveKV()};
au.onplaying=()=>{fails=0};
au.onended=()=>next(true);
au.onerror=()=>{if(!au.getAttribute('src'))return;say(`No se pudo reproducir “${cur()?.title}”.`);if(++fails<3&&S.qi<S.q.length-1)next(true)};
au.onseeking=()=>{last=au.currentTime};
const onTime=()=>{const t=P.t,d=t-last,s=cur();last=t;if(!s)return;
  if(d>0&&d<3&&!P.paused){heard+=d;const len=P.d||60;
    if(!log&&heard>=Math.min(30,len/2)){log={id:s.id,title:s.title,artist:s.artist,at:Date.now(),secs:0};S.plays.push(log);saveKV()}
    if(log)log.secs=Math.round(heard)}
  if(S.sleep&&Date.now()>S.sleep){S.sleep=0;P.pause()}
  tick()};
au.ontimeupdate=onTime;setInterval(()=>{if(isYT()&&ytOn)onTime()},500);
if('mediaSession'in navigator)for(const[k,f]of Object.entries({play:()=>P.play(),pause:()=>P.pause(),nexttrack:()=>next(),previoustrack:prev,seekto:e=>{P.seek(e.seekTime)}}))try{navigator.mediaSession.setActionHandler(k,f)}catch{}
addEventListener('pagehide',()=>log&&saveKV());

/* ---------- vistas ---------- */
const norm=s=>s.toLowerCase().normalize('NFD').replace(/[̀-ͯ]/g,'');
let sort='added';
const shown=()=>{const q=norm($('q').value.trim());return S.songs.filter(s=>!q||norm(s.title+' '+s.artist+' '+s.album).includes(q)).sort((a,b)=>sort==='added'?b.added-a.added:norm(a[sort]).localeCompare(norm(b[sort])))};
const row=(s,ctx)=>`<div class="row"><button class="go" data-a="song" data-id="${s.id}" data-c="${ctx}"><img class="cv" src="${esc(cv(s))}" alt="" loading="lazy"><span style="flex:1"><b class="cut${cur()===s?' on':''}">${esc(s.title)}</b><span class="cut dim">${s.src?({yt:"YouTube",au:"Audius"})[s.src]+", ":""}${esc(s.artist)}</span></span><span class="dim">${mm(s.dur)}</span></button><button data-a="menu" data-id="${s.id}" aria-label="Opciones de ${esc(s.title)}">${DOTS}</button></div>`;
const listOf=c=>c==='res'?found():c==='lib'?shown():c==='fav'?S.songs.filter(s=>s.fav):(S.lists.find(l=>l.id===c)?.ids||[]).map(byId).filter(Boolean);
const drawLib=()=>{const v=shown();
  $('lib').innerHTML=(S.songs.length?`<div class="tools"><button class="btn alt" data-a="mix">Aleatorio</button><select id="sort" aria-label="Ordenar" style="width:auto;flex:1">${[['added','Más recientes'],['title','Por título'],['artist','Por artista'],['album','Por álbum']].map(([k,t])=>`<option value="${k}"${k===sort?' selected':''}>${t}</option>`).join('')}</select></div>`:'')+
  (v.map(s=>row(s,'lib')).join('')||(S.songs.length?'<p class="note">No hay canciones con ese filtro.</p>':'<p class="note">Aquí quedan las canciones que guardes desde Buscar y los archivos que agregues de tu celular.</p>'))};
/* ---------- búsqueda en línea ---------- */
let R=[],rq='',busy=false,errs=[],turn=0;const cache=new Map();
const found=()=>R.filter(s=>S.from==='all'||s.src===S.from);
const get=async u=>{const r=await fetch(u);if(!r.ok){let m='';try{const e=(await r.json()).error;m=e?.errors?.[0]?.reason||''}catch{}throw Object.assign(new Error(m||r.status),{code:r.status})}return r.json()};
const put=s=>{const o=S.songs.find(x=>x.id===s.id);if(o)return o;T.set(s.id,s);return s};
const audius=async q=>{const j=await get(`https://api.audius.co/v1/tracks/${q?'search?query='+encodeURIComponent(q)+'&':'trending?'}limit=20&app_name=Tornamesa`);
  return(j.data||[]).filter(t=>/^\w+$/.test(t.id)&&t.is_streamable!==false&&t.access?.stream!==false).slice(0,20).map(t=>put({id:'au_'+t.id,src:'au',vid:t.id,title:(t.title||'').trim(),artist:t.user?.name||'',album:'',dur:t.duration||0,art:t.artwork?.['480x480']||t.artwork?.['150x150']||'',link:'https://audius.co'+(t.permalink||'')}))};
const iso=d=>{const m=/^P(?:(\d+)D)?T?(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?$/.exec(d||'')||[];return(+m[1]||0)*86400+(+m[2]||0)*3600+(+m[3]||0)*60+(+m[4]||0)};
const youtube=async q=>{const B='https://www.googleapis.com/youtube/v3/',k='&key='+encodeURIComponent(S.key);
  const a=await get(`${B}search?part=id&type=video&videoCategoryId=10&videoEmbeddable=true&maxResults=20&q=${encodeURIComponent(q)}${k}`),ids=(a.items||[]).map(i=>i.id.videoId).filter(i=>/^[\w-]+$/.test(i));if(!ids.length)return[];
  const b=await get(`${B}videos?part=snippet,contentDetails&id=${ids.join(',')}${k}`);
  return ids.map(i=>b.items.find(v=>v.id===i)).filter(Boolean).map(v=>{const n=v.snippet,ch=n.channelTitle.replace(/ - Topic$|VEVO$/,''),m=n.title.match(/^(.+?)\s+[-–—]\s+(.+)$/);
    return put({id:'yt_'+v.id,src:'yt',vid:v.id,title:(m?m[2]:n.title).replace(/\s*[(\[](official|video|audio|lyric|letra|visuali|hd|4k)[^)\]]*[)\]]/gi,'').trim()||n.title,artist:m?m[1]:ch,album:'',dur:iso(v.contentDetails.duration),art:n.thumbnails.medium?.url||n.thumbnails.default?.url||'',link:'https://www.youtube.com/watch?v='+v.id})})};
const YE={quotaExceeded:'Se acabaron las búsquedas gratis de YouTube por hoy.',dailyLimitExceeded:'Se acabaron las búsquedas gratis de YouTube por hoy.',rateLimitExceeded:'Se acabaron las búsquedas gratis de YouTube por ahora.',keyInvalid:'La clave de YouTube no es válida. Revísala en Fuentes.',badRequest:'La clave de YouTube no es válida. Revísala en Fuentes.',accessNotConfigured:'Falta activar YouTube Data API v3 en Google Cloud.',forbidden:'La clave de YouTube no permite usar esta página. Revisa sus restricciones.'};
const search=async q=>{rq=q;const n=++turn;busy=true;errs=[];R=[];drawFind();
  const one=async(k,f)=>{const c=k+q.toLowerCase();if(cache.has(c))return cache.get(c);const v=await f(q);if(v.length)cache.set(c,v);return v};
  const[y,a]=await Promise.allSettled([q&&S.key?one('yt',youtube):[],one('au',audius)]);if(n!==turn)return;
  if(y.reason)errs.push(YE[y.reason.message]||'No se pudo buscar en YouTube ('+y.reason.message+').');if(a.reason)errs.push('No se pudo conectar con Audius.');
  R=[...(y.value||[]),...(a.value||[])];busy=false;if(S.key&&y.value?.length)ytLoad().catch(()=>{});drawFind()};
const drawFind=()=>{const v=found();$('srcs').innerHTML=[['all','Todo'],['yt','YouTube'],['au','Audius']].map(([k,t])=>`<button class="btn${S.from===k?'':' alt'}" data-a="from" data-v="${k}" aria-pressed="${S.from===k}">${t}</button>`).join('');
  $('res').innerHTML=(S.key?'':'<div class="note"><p>Para buscar artistas conocidos, conecta YouTube con tu clave gratis. Audius ya funciona.</p><button class="btn" style="margin-top:10px" data-a="cfg">Conectar YouTube</button></div>')+errs.map(e=>`<p class="note" role="alert">${esc(e)}</p>`).join('')+
  (busy?'<p class="note">Buscando…</p>':`<h2>${rq?`Resultados de “${esc(rq)}”`:'Popular ahora en Audius'}</h2>`+(v.map(s=>row(s,'res')).join('')||`<p class="note">${!rq&&S.from==='yt'?'Escribe algo arriba para buscar en YouTube.':'No hay resultados.'}</p>`))};
const cfg=()=>{sheet(`<h2>Fuentes de música</h2><form id="fk"><label>Clave de YouTube Data API<input id="k-key" autocomplete="off" autocapitalize="off" spellcheck="false" placeholder="Pega tu clave aquí"></label><p class="dim" style="margin-top:8px">Se guarda solo en este navegador y se envía únicamente a Google al buscar. Déjala vacía para desconectar YouTube.</p><div class="tools"><button class="btn">Guardar</button><button type="button" class="btn alt" data-a="x">Cancelar</button></div></form><p>Audius no necesita clave.</p><p class="dim" style="margin-top:12px">Al usar YouTube aquí aceptas sus <a href="https://www.youtube.com/t/terms" target="_blank" style="color:inherit">condiciones</a> y la <a href="https://policies.google.com/privacy" target="_blank" style="color:inherit">política de privacidad de Google</a>.</p>`);$('k-key').value=S.key};
const drawLists=()=>{const L=S.list,o=S.lists.find(l=>l.id===L),v=L?listOf(L):0;
  $('v-lists').innerHTML=L?`<div class="top"><button class="btn alt" data-a="back">Volver</button>${o?'<button class="btn alt" data-a="dellist">Borrar lista</button>':''}</div><h1>${o?esc(o.name):'Favoritas'}</h1><p class="dim">${v.length} ${v.length===1?'canción':'canciones'}, ${mm(v.reduce((a,s)=>a+s.dur,0))}</p>${v.length?'<div class="tools"><button class="btn" data-a="playlist">Reproducir</button></div>':'<p class="note">Agrega canciones desde el menú de tres puntos de cada una.</p>'}${v.map(s=>row(s,L)).join('')}`
  :`<div class="top"><h1>Listas</h1><button class="btn" data-a="newlist">Nueva lista</button></div>${[{id:'fav',name:'Favoritas'},...S.lists].map(l=>{const n=listOf(l.id);return`<div class="row"><button class="go" data-a="open" data-id="${l.id}"><img class="cv" src="${esc(cv(n[0]||{title:l.name,artist:'',album:''}))}" alt=""><span><b class="cut">${esc(l.name)}</b><span class="dim">${n.length} ${n.length===1?'canción':'canciones'}</span></span></button></div>`}).join('')}`};
const top=(P,k)=>{const m=new Map();for(const p of P){const y=k(p),e=m.get(y)||{p,n:0,s:0};e.n++;e.s+=p.secs;m.set(y,e)}return[...m.values()].sort((a,b)=>b.n-a.n||b.s-a.s).slice(0,5)};
const drawStats=()=>{const now=Date.now(),P=S.plays.filter(p=>!S.range||p.at>now-S.range*864e5),mins=Math.round(P.reduce((a,p)=>a+p.secs,0)/60);
  const bars=(t,f)=>{const m=t[0]?.n||1;return t.map(e=>`<div class="hb"><b class="cut">${f(e.p)}</b><span>${e.n} ${e.n===1?'vez':'veces'}</span><i style="width:${e.n/m*100}%"></i></div>`).join('')};
  const d=[...Array(7)].map((_,i)=>{const x=new Date();x.setHours(12,0,0,0);x.setDate(x.getDate()-6+i);return{l:x.toLocaleDateString('es-CL',{weekday:'short'}).slice(0,3),m:S.plays.filter(p=>new Date(p.at).toDateString()===x.toDateString()).reduce((a,p)=>a+p.secs,0)/60}}),mx=Math.max(1,...d.map(x=>x.m));
  $('v-stats').innerHTML=`<h1>Tu resumen</h1><div class="tools">${[[7,'7 días'],[30,'30 días'],[365,'Un año'],[0,'Todo']].map(([n,t])=>`<button class="btn${S.range===n?'':' alt'}" style="padding:0 14px" data-a="range" data-n="${n}" aria-pressed="${S.range===n}">${t}</button>`).join('')}</div>
  <div class="nums"><div><b>${mins}</b>minutos escuchados</div><div><b>${P.length}</b>${P.length===1?'escucha':'escuchas'}</div></div>
  ${P.length?`<h2>Tus canciones</h2>${bars(top(P,p=>p.id),p=>esc(p.title))}<h2>Tus artistas</h2>${bars(top(P,p=>p.artist),p=>esc(p.artist))}`:'<p class="note">Todavía no hay escuchas en este período.</p>'}
  <h2>Minutos en los últimos 7 días</h2><div class="days">${d.map(x=>`<div>${Math.round(x.m)}<i style="height:${x.m/mx*96}px"></i>${x.l}</div>`).join('')}</div>
  <p class="dim" style="margin-top:20px">Una escucha cuenta a los 30 segundos, o a la mitad si la canción dura menos de un minuto.</p>`};
const drawMini=()=>{const s=cur();$('mini').hidden=!s;if(s)$('mini').innerHTML=`<button class="go" data-a="now" aria-label="Abrir reproductor"><img class="cv" src="${esc(cv(s))}" alt=""><span><b class="cut">${esc(s.title)}</b><span class="cut">${esc(s.artist)}</span></span></button><button data-a="play" aria-label="${P.paused?'Reproducir':'Pausar'}">${P.paused?PLAY:PAUSE}</button><button data-a="next" aria-label="Siguiente"><svg class="i" viewBox="0 0 24 24"><path class="f" d="M5 5v14l11-7z"/><path d="M19 5v14"/></svg></button>`};
let L=[],Lfor=null;
const drawNow=()=>{const s=cur();if(!s)return;if($('ncv').dataset.id!==s.id){$('ncv').dataset.id=s.id;delete $('ncv').dataset.f;$('ncv').src=cv(s)}$('nt').textContent=s.title;$('na').textContent=s.artist+(s.album?', '+s.album:'');$('nmenu').dataset.id=$('nfav').dataset.id=s.id;
  $('nfav').classList.toggle('on',!!s.fav);$('nfav').setAttribute('aria-pressed',!!s.fav);$('nfav').querySelector('path').style.fill=s.fav?'currentColor':'none';
  $('bplay').innerHTML=P.paused?PLAY:PAUSE;$('bplay').setAttribute('aria-label',P.paused?'Reproducir':'Pausar');
  $('bshuf').classList.toggle('on',S.shuf);$('bshuf').setAttribute('aria-pressed',S.shuf);$('brep').innerHTML=REP(S.rep===2);$('brep').classList.toggle('on',S.rep>0);$('brep').setAttribute('aria-label',['Repetir: no','Repetir todo','Repetir esta canción'][S.rep]);
  $('disc').classList.toggle('go',!P.paused);$('disc').hidden=S.lyr;$('lyr').hidden=!S.lyr;$('blyr').textContent=S.lyr?(s.src==='yt'?'Ocultar letra':'Ver vinilo'):'Ver letra';
  const key=s.id+(s.lyrics||'');if(Lfor!==key){Lfor=key;L=[];for(const l of(s.lyrics||'').split(/\r?\n/)){const ts=[...l.matchAll(/\[(\d+):(\d+(?:\.\d+)?)\]/g)],x=l.replace(/\[[^\]]*\]/g,'').trim();for(const t of ts)L.push({t:t[1]*60+ +t[2],x})}L.sort((a,b)=>a.t-b.t);
    $('lyr').innerHTML=L.length?L.map(l=>`<p>${esc(l.x)||'&nbsp;'}</p>`).join(''):s.lyrics?`<p class="txt">${esc(s.lyrics)}</p>`:`<p class="txt">Esta canción no tiene letra.</p><button class="btn" style="font-size:16px" data-a="edit" data-id="${s.id}">Agregar letra</button>`;$('lyr').scrollTop=0}
  tick()};
let li=-1;
const tick=()=>{const s=cur();if(!s)return;const d=P.d,t=P.t;
  if(!dragging){$('seek').value=d?t/d*1000:0;$('t0').textContent=mm(t)}$('t1').textContent=mm(d);
  $('bsleep').textContent=S.sleep?`Se apaga en ${Math.max(1,Math.ceil((S.sleep-Date.now())/6e4))} min`:'Temporizador';
  if(S.lyr&&L.length){let i=-1;while(i+1<L.length&&L[i+1].t<=t+.2)i++;const e=$('lyr').children[i],o=$('lyr').querySelector('.cur');if(e!==o){o?.classList.remove('cur');if(e){e.classList.add('cur');$('lyr').scrollTo({top:e.offsetTop-$('lyr').offsetTop-$('lyr').clientHeight/3,behavior:'smooth'})}}}};
const draw=()=>{for(const t of['find','lib','lists','stats'])$('v-'+t).hidden=S.tab!==t;document.querySelectorAll('nav button').forEach(b=>b.setAttribute('aria-current',b.dataset.v===S.tab));
  ({find:drawFind,lib:drawLib,lists:drawLists,stats:drawStats})[S.tab]();drawMini()};

/* ---------- diálogos ---------- */
const sheet=h=>{dlg.innerHTML=h;if(!dlg.open)dlg.showModal();dlg.scrollTop=0};
const opt=(a,t,x='')=>`<button class="opt" data-a="${a}" ${x}>${t}</button>`;
const X='<div class="tools"><button class="btn alt" data-a="x">Cerrar</button></div>';
const edit=(s,v)=>{sheet(`<h2>Editar canción</h2><form id="fe" data-id="${s.id}"><label>Título<input id="e-title"></label><label>Artista<input id="e-artist"></label><label>Álbum<input id="e-album"></label><label>Letra<textarea id="e-lyrics" rows="7" placeholder="Pega la letra. Con tiempos como [01:23.45] se sincroniza sola."></textarea></label><div class="tools"><button class="btn">Guardar</button><button type="button" class="btn alt" data-a="x">Cancelar</button></div></form>`);for(const k of['title','artist','album','lyrics'])$('e-'+k).value=(v||s)[k]||''};
const newList=(id,v)=>{sheet(`<h2>Nueva lista</h2><form id="fl" data-id="${id||''}"><input id="l-name" aria-label="Nombre de la lista" placeholder="Nombre de la lista" required maxlength="60"><div class="tools"><button class="btn">Crear</button><button type="button" class="btn alt" data-a="x">Cancelar</button></div></form>`);$('l-name').value=v||'';$('l-name').focus()};
const queue=()=>sheet(`<h2>A continuación</h2>${S.q.map((id,i)=>({s:byId(id),i})).filter(x=>x.s&&x.i>S.qi).slice(0,100).map(({s,i})=>`<div class="row"><button class="go" data-a="jump" data-n="${i}"><img class="cv" src="${esc(cv(s))}" alt=""><span><b class="cut">${esc(s.title)}</b><span class="cut dim">${esc(s.artist)}</span></span></button><button data-a="unq" data-n="${i}" aria-label="Quitar de la cola"><svg class="i" viewBox="0 0 24 24"><path d="M6 6l12 12M18 6L6 18"/></svg></button></div>`).join('')||'<p>No queda nada en la cola.</p>'}${X}`);

const A={
  pick:()=>$('file').click(),tab:b=>{S.tab=b.dataset.v;S.list=null;draw();document.querySelector('main').scrollTop=0},
  song:b=>playFrom(listOf(b.dataset.c).map(s=>s.id),b.dataset.id),
  mix:()=>{const v=shown().map(s=>s.id);if(v.length){S.shuf=true;playFrom(v,v[Math.floor(Math.random()*v.length)])}},
  play:toggle,next:()=>next(),prev,now:()=>{$('now').hidden=false;document.body.classList.add('now');drawNow()},from:b=>{S.from=b.dataset.v;drawFind()},cfg:()=>cfg(),keep:b=>{keep(b.dataset.id);dlg.close();draw();say('Guardada en Mías.')},
  close:()=>{$('now').hidden=true;document.body.classList.remove('now');draw()},
  fav:b=>{const s=byId(b.dataset.id);s.fav=!s.fav;keep(s.id);dlg.close();draw();drawNow()},
  shuf:()=>{S.shuf=!S.shuf;const c=S.q[S.qi];if(S.shuf)S.q=[...S.q.slice(0,S.qi+1),...mix(S.q.slice(S.qi+1))];else{const o=listOf('lib').map(s=>s.id),r=S.q.slice(S.qi+1).sort((a,b)=>o.indexOf(a)-o.indexOf(b));S.q=[...S.q.slice(0,S.qi+1),...r]}S.qi=S.q.lastIndexOf(c,S.qi);saveKV();drawNow()},
  rep:()=>{S.rep=(S.rep+1)%3;saveKV();drawNow()},lyr:()=>{S.lyr=!S.lyr;drawNow()},queue,
  jump:b=>{S.qi=+b.dataset.n;dlg.close();start()},unq:b=>{S.q.splice(+b.dataset.n,1);queue()},
  sleep:()=>sheet(`<h2>Apagar la música en</h2>${[15,30,45,60].map(n=>opt('setsleep',n+' minutos',`data-n="${n}"`)).join('')}${S.sleep?opt('setsleep','Cancelar temporizador','data-n="0"'):''}${X}`),
  setsleep:b=>{S.sleep=+b.dataset.n?Date.now()+b.dataset.n*6e4:0;dlg.close();tick()},
  menu:b=>{const s=byId(b.dataset.id),i=`data-id="${s.id}"`,l=S.lists.find(l=>l.id===S.list);sheet(`<h2>${esc(s.title)}</h2>${opt('after','Reproducir a continuación',i)}${opt('last','Agregar al final de la cola',i)}${opt('fav',s.fav?'Quitar de favoritas':'Agregar a favoritas',i)}${opt('tolist','Agregar a una lista',i)}${l&&S.tab==='lists'?opt('unlist','Quitar de esta lista',i):''}${own(s.id)?opt('edit','Editar datos y letra',i)+opt('del','Borrar de la app',i):opt('keep','Guardar en Mías',i)}${s.link?`<a class="opt" style="color:inherit;line-height:48px" href="${esc(s.link)}" target="_blank" rel="noopener">Abrir en ${s.src==='yt'?'YouTube':'Audius'}</a>`:''}${X}`)},
  after:b=>{S.qi<0?playFrom([b.dataset.id],b.dataset.id):S.q.splice(S.qi+1,0,b.dataset.id);dlg.close()},
  last:b=>{S.qi<0?playFrom([b.dataset.id],b.dataset.id):S.q.push(b.dataset.id);dlg.close()},
  tolist:b=>sheet(`<h2>Agregar a</h2>${S.lists.map(l=>opt('put',esc(l.name),`data-id="${b.dataset.id}" data-l="${l.id}"`)).join('')}${opt('newlist','Nueva lista…',`data-id="${b.dataset.id}"`)}${X}`),
  put:b=>{keep(b.dataset.id);const l=S.lists.find(l=>l.id===b.dataset.l);if(!l.ids.includes(b.dataset.id))l.ids.push(b.dataset.id);saveKV();dlg.close();draw()},
  unlist:b=>{const l=S.lists.find(l=>l.id===S.list);l.ids=l.ids.filter(i=>i!==b.dataset.id);saveKV();dlg.close();draw()},
  newlist:b=>newList(b.dataset.id),edit:b=>edit(byId(b.dataset.id)),
  del:b=>{sheet(`<h2>¿Borrar “${esc(byId(b.dataset.id).title)}” de la app?</h2><p>También sale de tus listas. Si es un archivo, el original de tu celular no se toca.</p><div class="tools"><button class="btn" data-a="del2" data-id="${b.dataset.id}">Borrar</button><button class="btn alt" data-a="x">Cancelar</button></div>`)},
  del2:async b=>{const id=b.dataset.id,c=S.q[S.qi];try{await tx('songs','readwrite',o=>o.delete(id))}catch{}
    if(c===id){halt();A.close()}T.delete(id);
    S.songs=S.songs.filter(s=>s.id!==id);S.lists.forEach(l=>l.ids=l.ids.filter(i=>i!==id));S.q=S.q.filter(i=>i!==id);S.qi=c===id?-1:S.q.indexOf(c);if(c===id)S.q=[];saveKV();dlg.close();draw()},
  open:b=>{S.list=b.dataset.id;draw()},back:()=>{S.list=null;draw()},playlist:()=>{const v=listOf(S.list).map(s=>s.id);playFrom(v,S.shuf?v[Math.floor(Math.random()*v.length)]:v[0])},
  dellist:()=>sheet(`<h2>¿Borrar esta lista?</h2><p>Las canciones siguen en la app.</p><div class="tools"><button class="btn" data-a="dellist2">Borrar</button><button class="btn alt" data-a="x">Cancelar</button></div>`),
  dellist2:()=>{S.lists=S.lists.filter(l=>l.id!==S.list);S.list=null;saveKV();dlg.close();draw()},
  range:b=>{S.range=+b.dataset.n;draw()},x:()=>dlg.close()};
document.addEventListener('click',e=>{if(e.target===dlg)return dlg.close();const b=e.target.closest('[data-a]');if(b)A[b.dataset.a](b)});
document.addEventListener('submit',e=>{e.preventDefault();const f=e.target;
  if(f.id==='fe'){const s=byId(f.dataset.id);for(const k of['title','artist','album','lyrics'])s[k]=$('e-'+k).value.trim();s.title||='Sin título';keep(s.id);dlg.close();draw();drawNow()}
  if(f.id==='ff'){$('fq').blur();search($('fq').value.trim())}
  if(f.id==='fk'){S.key=$('k-key').value.trim();saveKV();dlg.close();search($('fq').value.trim())}
  if(f.id==='fl'){const n=$('l-name').value.trim();if(!n)return;if(f.dataset.id)keep(f.dataset.id);S.lists.push({id:'l'+Date.now().toString(36),name:n,ids:f.dataset.id?[f.dataset.id]:[]});saveKV();dlg.close();draw()}});
$('file').onchange=e=>{const f=[...e.target.files];e.target.value='';if(f.length)addFiles(f)};
$('q').oninput=drawLib;
document.addEventListener('change',e=>{if(e.target.id==='sort'){sort=e.target.value;drawLib()}});
$('seek').oninput=()=>{dragging=true;$('t0').textContent=mm($('seek').value/1000*P.d)};
$('seek').onchange=()=>{dragging=false;P.seek($('seek').value/1000*P.d)};
document.addEventListener('error',e=>{const i=e.target;if(i.tagName==='IMG'&&!i.dataset.f){i.dataset.f=1;i.src=cv({title:i.src,artist:'',album:''})}},true);
addEventListener('keydown',e=>{if(e.key==='Escape'&&!dlg.open&&!$('now').hidden)A.close()});

const boot=async()=>{db=await openDB();try{S.songs=await tx('songs','readonly',s=>s.getAll())||[];const k=await tx('kv','readonly',s=>s.get('state'));if(k)Object.assign(S,k)}catch{}
  draw();search('');if(!db)say('Este navegador no deja guardar: todo durará solo mientras la app esté abierta.',1)};
boot();
}
