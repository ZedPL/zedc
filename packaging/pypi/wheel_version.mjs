// Convert release tags to PEP 440 spellings used in wheel filenames and metadata.
export function wheelVersion(tag) {
  const release = tag.replace(/^v/, "");
  const [publicVersion, localVersion, extra] = release.split("+");
  if (extra !== undefined || (localVersion !== undefined && !/^[a-z0-9]+(?:[._-][a-z0-9]+)*$/i.test(localVersion))) {
    throw new Error(`Invalid local version in PyPI release tag: ${tag}`);
  }
  const match = /^(\d+\.\d+\.\d+)-(alpha|a|beta|b|rc|dev|post)(?:[.-]?(\d+))?$/i.exec(publicVersion);
  let version = publicVersion;
  if (match) {
    const phase = { alpha: "a", a: "a", beta: "b", b: "b", rc: "rc", dev: ".dev", post: ".post" }[match[2].toLowerCase()];
    const number = (match[3] || "0").replace(/^0+/, "") || "0";
    version = match[1] + phase + number;
  } else if (!/^\d+(?:\.\d+)*(?:(?:a|b|rc)\d+)?(?:\.post\d+)?(?:\.dev\d+)?$/.test(publicVersion)) {
    throw new Error(`Release tag has no supported PyPI prerelease spelling: ${tag}`);
  }
  return localVersion === undefined ? version : version + "+" + localVersion.toLowerCase().replace(/[-_]/g, ".");
}
