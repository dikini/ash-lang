const filter = document.querySelector('#catalog-filters');
const search = document.querySelector('#catalog-search');
const status = document.querySelector('#catalog-status');
const counter = document.querySelector('#catalog-count');
const rows = [...document.querySelectorAll('.catalog-row')];

function updateCatalog() {
    const query = search.value.trim().toLowerCase();
    let visible = 0;
    for (const row of rows) {
        const statuses = row.dataset.statuses.split(' ');
        const matchesQuery = row.dataset.search.includes(query);
        const matchesStatus = status.value === '' || statuses.includes(status.value);
        row.hidden = !matchesQuery || !matchesStatus;
        visible += Number(!row.hidden);
    }
    counter.textContent = `${visible} of ${rows.length} workloads`;
    document.querySelector('#catalog-empty').hidden = visible > 0;
}

function revealEvidence() {
    const destination = document.getElementById(window.location.hash.slice(1));
    if (!destination) return;
    let details = destination.closest('details');
    while (details) {
        details.open = true;
        details = details.parentElement.closest('details');
    }
    destination.scrollIntoView();
}

filter.hidden = false;
filter.addEventListener('submit', (event) => event.preventDefault());
search.addEventListener('input', updateCatalog);
status.addEventListener('change', updateCatalog);
window.addEventListener('hashchange', revealEvidence);
document.addEventListener('click', (event) => {
    const link = event.target.closest('a[href^="#"]');
    if (link && link.hash === window.location.hash) revealEvidence();
});
revealEvidence();
